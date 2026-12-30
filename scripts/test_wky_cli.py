#!/usr/bin/env python3
"""Comprehensive test suite for the `wky` user-facing CLI wrapper."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_cmd(cmd, cwd=None, env=None, timeout=120):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("wky", nargs="?", default=str(ROOT / "build-cmake" / "wky"))
    ap.add_argument("still", nargs="?", default=str(ROOT / "build-cmake" / "still"))
    args = ap.parse_args()
    wky = str(Path(args.wky).resolve())
    still = str(Path(args.still).resolve())

    with tempfile.TemporaryDirectory(prefix="wky-cli-test-") as t:
        td = Path(t).resolve()
        print("Testing wky CLI wrapper...")

        # 1. --version, --help, explain, and raw still passthrough
        r = run_cmd([wky, "--version"], cwd=td)
        assert r.returncode == 0 and "wky " in r.stdout and "still " in r.stdout, r
        r = run_cmd([wky, "--help"], cwd=td)
        assert r.returncode == 0 and "--verify-all" in r.stdout and "--asm-gate" in r.stdout, r
        r = run_cmd([wky, "help", "release"], cwd=td)
        assert r.returncode == 0 and "policy.toml" in r.stdout, r
        r = run_cmd([wky, "explain", "E0009"], cwd=td)
        assert r.returncode == 0 and "E0009" in r.stdout, r
        r = run_cmd([wky, "still", "--version"], cwd=td)
        assert r.returncode == 0 and r.stdout.strip().startswith("still "), r
        print("  [ok] version, help, explain, still passthrough")

        # 2. Safe-by-default flags & dry-run inspection + customization overrides
        sample = td / "safe.wky"
        sample.write_text(
            "fn u64 dbl(u64 x) { return x + x; }\n"
            "pub fn i32 main() { u64 v = dbl(21); if (v == 42) { println(\"ok42\"); return 0; } return 1; }\n"
        )
        r = run_cmd([wky, "build", "--dry-run", str(sample)], cwd=td)
        assert r.returncode == 0, r
        cmd_s = r.stdout
        for flag in ("--verify-all", "--asm-gate", "--bounds-check=safe", "-O2", "--vc-cache-dir=", "--emit-deps"):
            assert flag in cmd_s, (flag, cmd_s)
        # Check customization overrides cleanly replace defaults without duplicates
        r = run_cmd([wky, "build", "--dry-run", "--contracts", "--no-asm-gate", "-g", "--native", "--lto",
                     "--max-stack-bytes", "4096", str(sample)], cwd=td)
        assert r.returncode == 0, r
        ov = r.stdout
        assert "--verify-contracts" in ov and "--verify-all" not in ov, ov
        assert "--asm-gate" not in ov and "-O0" in ov and "-g" in ov, ov
        assert "--target-cpu=native" in ov and "--lto" in ov and "--max-stack-bytes 4096" in ov, ov
        # Debug + explicit -O2 respects -O2
        r = run_cmd([wky, "build", "--dry-run", "-g", "-O2", str(sample)], cwd=td)
        assert r.returncode == 0 and "-O2" in r.stdout and "-O0" not in r.stdout, r.stdout
        print("  [ok] safe default flags & customization overrides")

        # 3. Incompatible safety options rejected upfront
        for bad in (
            ["release", "--draft", str(sample)],
            ["release", "--no-asm-gate", str(sample)],
            ["release", "--bounds-check=never", str(sample)],
            ["build", "--strict", "--draft", str(sample)],
            ["build", "--release", "--contracts", str(sample)],
        ):
            r = run_cmd([wky, *bad], cwd=td)
            assert r.returncode == 2, (bad, r)
        print("  [ok] incompatible safety flags rejected")

        # Exercise cache creation and cleanup in these temporary projects even in cold CI.
        cache_env = os.environ.copy()
        cache_env.pop("WKY_NO_VC_CACHE", None)
        # 4. Real build & run + zero CWD pollution + clean stdout on `wky run`
        r = run_cmd([wky, "build", str(sample)], cwd=td, env=cache_env)
        assert r.returncode == 0, r.stderr + r.stdout
        assert (td / "safe").exists()
        # No stray output.o / output.bc / output.ll in CWD!
        for stray in ("output.o", "output.bc", "output.ll"):
            assert not (td / stray).exists(), f"stray {stray} left in cwd"
        assert (td / ".wky-cache" / "shards").is_dir()
        assert (td / ".wky-build").is_dir()
        # `wky run` keeps stdout pure (only program output, no compiler inventory noise)
        r = run_cmd([wky, "run", str(sample)], cwd=td)
        assert r.returncode == 0 and r.stdout == "ok42\n", (r.returncode, r.stdout, r.stderr)
        # Second `wky run -v` hits incremental up-to-date skip!
        time.sleep(0.05)
        r = run_cmd([wky, "run", "-v", str(sample)], cwd=td)
        assert r.returncode == 0 and r.stdout == "ok42\n" and "up-to-date:" in r.stderr, (r.stdout, r.stderr)
        # `--force` rebuilds cleanly
        r = run_cmd([wky, "run", "-v", "--force", str(sample)], cwd=td)
        assert r.returncode == 0 and "[wky] exec:" in r.stderr, r.stderr
        print("  [ok] build, clean-stdout run, incremental up-to-date skip, zero CWD clutter")

        # 5. Safety enforcement by default vs --contracts / --draft escape hatches
        overflow_f = td / "ov.wky"
        overflow_f.write_text("pub fn u32 boom(u32 a, u32 b) { return a + b; }\npub fn i32 main() { return 0; }\n")
        r = run_cmd([wky, "check", str(overflow_f)], cwd=td)
        assert r.returncode != 0, "unchecked overflow must be rejected by default wky check (--verify-all)"
        r = run_cmd([wky, "build", "--draft", str(overflow_f), "-o", str(td / "ov_draft")], cwd=td)
        assert r.returncode == 0, r.stderr

        vec_f = td / "vpush.wky"
        vec_f.write_text("pub fn i32 main() { vec<i32> v = {}; v.push(1); return 0; }\n")
        assert run_cmd([wky, "check", str(vec_f)], cwd=td).returncode != 0
        assert run_cmd([wky, "check", "--contracts", str(vec_f)], cwd=td).returncode == 0
        print("  [ok] default --verify-all safety enforcement + --contracts/--draft overrides")

        # 6. `wky init` (bin, lib, spec) + zero-arg project discovery (from root & subdir) + depfile invalidation
        proj = td / "myapp"
        r = run_cmd([wky, "init", str(proj)], cwd=td)
        assert r.returncode == 0 and (proj / "wky.toml").exists() and (proj / "src" / "main.wky").exists(), r
        # Freshly initialized project must already pass `wky fmt --check`
        r = run_cmd([wky, "fmt", "--check"], cwd=proj)
        assert r.returncode == 0, (r.returncode, r.stdout, r.stderr)
        # Add imported helper so we verify transitive depfile invalidation too!
        (proj / "src" / "helper.wky").write_text(
            "pub fn u64 val() ensures return == 10 { return 10; }\n"
        )
        (proj / "src" / "main.wky").write_text(
            "import \"helper.wky\";\n"
            "pub fn i32 main() { u64 v = val(); println(\"v={v}\"); return 0; }\n"
        )
        # Run with ZERO args from project root and from nested `src/` subdir!
        r = run_cmd([wky, "run"], cwd=proj, env=cache_env)
        assert r.returncode == 0 and r.stdout == "v=10\n", (r.stdout, r.stderr)
        r = run_cmd([wky, "run", "-v"], cwd=proj / "src")
        assert r.returncode == 0 and r.stdout == "v=10\n" and "up-to-date:" in r.stderr, (r.stdout, r.stderr)
        # Modify imported helper.wky -> must rebuild automatically!
        time.sleep(0.05)
        (proj / "src" / "helper.wky").write_text(
            "pub fn u64 val() ensures return == 99 { return 99; }\n"
        )
        r = run_cmd([wky, "run"], cwd=proj)
        assert r.returncode == 0 and r.stdout == "v=99\n", (r.stdout, r.stderr)
        # `wky verify` prints inventory + contract explain + vc-cache stats
        r = run_cmd([wky, "verify"], cwd=proj)
        assert r.returncode == 0 and "inventory summary:" in r.stdout and "vc-cache:" in r.stdout, r.stdout
        # `wky build` on directory target
        r = run_cmd([wky, "build", str(proj), "-o", str(td / "myapp_bin")], cwd=td)
        assert r.returncode == 0 and (td / "myapp_bin").exists(), r.stderr
        assert run_cmd([str(td / "myapp_bin")]).stdout == "v=99\n"

        # Library & spec projects
        mylib = td / "mylib"
        assert run_cmd([wky, "init", "--lib", str(mylib)], cwd=td).returncode == 0
        r = run_cmd([wky, "build"], cwd=mylib)
        assert r.returncode == 0 and (mylib / "libmylib.a").exists(), (r.stdout, r.stderr)

        myspec = td / "myspec"
        assert run_cmd([wky, "init", "--spec", str(myspec)], cwd=td).returncode == 0
        assert run_cmd([wky, "build"], cwd=myspec).returncode == 0
        print("  [ok] wky init (bin/lib/spec), zero-arg discovery, subdir walk-up, depfile invalidation")

        # 7. Multi-file `.wky` bundling + companion `.c` compilation
        multi = td / "multi"
        multi.mkdir()
        (multi / "math_mod.wky").write_text(
            "pub fn u64 add_safe(u64 a, u64 b) requires a <= 1000 && b <= 1000 ensures return == a + b { return a + b; }\n"
        )
        (multi / "entry.wky").write_text(
            "pub fn i32 main() { u64 r = add_safe(19, 23); println(\"sum={r}\"); return 0; }\n"
        )
        r = run_cmd([wky, "run", str(multi / "entry.wky"), str(multi / "math_mod.wky")], cwd=multi)
        assert r.returncode == 0 and r.stdout == "sum=42\n", (r.returncode, r.stdout, r.stderr)

        cdir = td / "ccomp"
        cdir.mkdir()
        (cdir / "native_add.c").write_text("int c_add42(int x) { return x + 42; }\n")
        (cdir / "use_c.wky").write_text(
            "extern fn i32 c_add42(i32 x);\n"
            "pub fn i32 main() { i32 v = 0; unsafe { v = c_add42(8); } println(\"c={v}\"); return 0; }\n"
        )
        r = run_cmd([wky, "run", "--contracts", str(cdir / "use_c.wky"), str(cdir / "native_add.c")], cwd=cdir)
        assert r.returncode == 0 and r.stdout == "c=50\n", (r.returncode, r.stdout, r.stderr)
        print("  [ok] multi-file .wky bundling + companion .c compilation")

        # 8. `wky test` auto-discovery of `tests/*.wky`
        tproj = td / "tproj"
        assert run_cmd([wky, "init", str(tproj)], cwd=td).returncode == 0
        (tproj / "tests").mkdir()
        (tproj / "tests" / "math_test.wky").write_text(
            "fn u64 sq(u64 x) requires x <= 1000 ensures return == x * x { return x * x; }\n"
            "@test fn void test_sq() { u64 v = sq(7); if (v != 49) { println(\"FAIL\"); } }\n"
            "pub fn i32 main() { return 0; }\n"
        )
        r = run_cmd([wky, "test"], cwd=tproj)
        assert r.returncode == 0 and "1/1 test files passed" in r.stdout, (r.returncode, r.stdout, r.stderr)
        print("  [ok] wky test auto-discovery")

        # 9. `wky fmt` (--check, atomic in-place, idempotent) + `wky clean`
        fmt_f = td / "ugly.wky"
        fmt_f.write_text("pub fn i32 main(){u64 x=1;return 0;}\n")
        r = run_cmd([wky, "fmt", "--check", str(fmt_f)], cwd=td)
        assert r.returncode == 1, r
        r = run_cmd([wky, "fmt", str(fmt_f)], cwd=td)
        assert r.returncode == 0, r
        r = run_cmd([wky, "fmt", "--check", str(fmt_f)], cwd=td)
        assert r.returncode == 0, r
        # `wky clean` removes .wky-build only; `--all` removes .wky-cache too
        assert (proj / ".wky-build").is_dir() and (proj / ".wky-cache").is_dir()
        assert run_cmd([wky, "clean"], cwd=proj).returncode == 0
        assert not (proj / ".wky-build").exists() and (proj / ".wky-cache").is_dir()
        assert run_cmd([wky, "clean", "--all"], cwd=proj).returncode == 0
        assert not (proj / ".wky-cache").exists()
        print("  [ok] wky fmt (check + atomic in-place) and wky clean / clean --all")

        # 10. `wky release` with auto-loaded policy.toml, auto-emitted .release.json, and auto cvc5/ethos discovery
        has_tools = (
            (ROOT / "third_party" / "cvc5-bin").is_dir()
            and (ROOT / "third_party" / "ethos-bin" / "ethos").exists()
        ) or (shutil.which("cvc5") and shutil.which("ethos"))
        if has_tools:
            rproj = td / "relproj"
            rproj.mkdir()
            (rproj / "wky.toml").write_text(
                '[package]\nname = "relmod"\nversion = "1.0.0"\nkind = "lib"\nentry = "src/lib.wky"\n'
            )
            (rproj / "policy.toml").write_text(
                'owner = "core"\nmax_stack_bytes = 512\nallow_effects = ["pure"]\n'
                'allow_trusted_extern = false\nforbid_incomplete_generics = true\n'
            )
            (rproj / "src").mkdir()
            (rproj / "src" / "lib.wky").write_text(
                "pub fn u64 safe_inc(u64 x) ensures return >= x {\n"
                "    if (x == 18446744073709551615) { return x; }\n"
                "    return x + 1;\n"
                "}\n"
            )
            # Strip cvc5/ethos from PATH to verify wky auto-discovers bundled tools!
            clean_env = dict(os.environ)
            clean_env["PATH"] = "/usr/bin:/bin:/opt/homebrew/bin:/usr/local/bin"
            clean_env.pop("WKY_ETHOS_CPC_SIG", None)
            r = run_cmd([wky, "release", "-v"], cwd=rproj, env=clean_env)
            assert r.returncode == 0, (r.returncode, r.stdout, r.stderr)
            assert "auto-loaded release policy:" in r.stderr, r.stderr
            assert (rproj / "librelmod.a").exists()
            man = rproj / "librelmod.a.release.json"
            assert man.exists(), "missing auto-emitted release manifest"
            mdata = json.loads(man.read_text())
            assert mdata.get("package", {}).get("name") == "relmod" or "proof_identities" in mdata, mdata
            print("  [ok] wky release (auto policy.toml, auto .release.json, auto cvc5/ethos/Cpc.eo)")

        # 11. `-c` object compilation + `--still` explicit override
        r = run_cmd([wky, "build", "-c", "--still", still, str(sample), "-o", str(td / "safe_obj.o")], cwd=td)
        assert r.returncode == 0 and (td / "safe_obj.o").exists(), r.stderr
        print("  [ok] -c object output and --still override")

        # 12. Adversarial edge cases: missing option values, bidirectional flag conflicts,
        #     spaces in paths, `--` run args + exit codes, dry-run zero side effects,
        #     --force companion rebuild, --emit-ir isolation, .wgen sidecar auto-discovery,
        #     and missing `still` error reporting.
        for bad_opt in (["build", "-o"], ["build", "--still"], ["build", "--manifest"], ["build", "--link-object"]):
            r = run_cmd([wky, *bad_opt], cwd=td)
            assert r.returncode == 2 and "requires an argument" in r.stderr, (bad_opt, r)

        for conflict in (
            ["build", "--contracts", "--release", str(sample)],
            ["build", "--release", "--contracts", str(sample)],
            ["build", "--contracts", "--strict", str(sample)],
            ["build", "--strict", "--contracts", str(sample)],
            ["build", "--draft", "--strict", str(sample)],
            ["build", "--strict", "--draft", str(sample)],
        ):
            r = run_cmd([wky, *conflict], cwd=td)
            assert r.returncode == 2, (conflict, r)

        # Spaces in paths + incremental skip
        spdir = td / "dir with spaces"
        spdir.mkdir()
        spfile = spdir / "my app.wky"
        spfile.write_text('pub fn i32 main() { println("space-ok"); return 0; }\n')
        r = run_cmd([wky, "run", str(spfile)], cwd=spdir)
        assert r.returncode == 0 and r.stdout == "space-ok\n", (r.returncode, r.stdout, r.stderr)
        r = run_cmd([wky, "run", "-v", str(spfile)], cwd=spdir)
        assert r.returncode == 0 and r.stdout == "space-ok\n" and "[wky] up-to-date:" in r.stderr, r

        # `wky run` preserves non-zero program exit code and forwards args after `--`
        rcfile = td / "exit_code.wky"
        rcfile.write_text(
            'pub fn i32 main() {\n'
            '    i32 n = std.process.arg_count();\n'
            '    if (n >= 3) {\n'
            '        str a1 = std.process.arg_at(1);\n'
            '        str a2 = std.process.arg_at(2);\n'
            '        println("argc={n}|{a1}|{a2}");\n'
            '    }\n'
            '    return 7;\n'
            '}\n'
        )
        r = run_cmd([wky, "run", "--contracts", str(rcfile), "--", "alpha", "beta"], cwd=td)
        assert r.returncode == 7 and r.stdout == "argc=3|alpha|beta\n", (r.returncode, r.stdout, r.stderr)

        # `--dry-run` on multi-file + `.c` must NOT create `.wky-build/`
        drydir = td / "dry_only"
        drydir.mkdir()
        (drydir / "a.wky").write_text("pub fn i32 main() { return 0; }\n")
        (drydir / "b.wky").write_text("pub fn i32 helper() { return 1; }\n")
        (drydir / "c.c").write_text("int k(void) { return 2; }\n")
        r = run_cmd([wky, "build", "--dry-run", str(drydir / "a.wky"), str(drydir / "b.wky"), str(drydir / "c.c")], cwd=drydir)
        assert r.returncode == 0 and not (drydir / ".wky-build").exists(), (r, list(drydir.iterdir()))

        # `--force` rebuilds companion `.c` object even when unchanged
        r = run_cmd([wky, "build", "--contracts", "-v", "--force", str(cdir / "use_c.wky"), str(cdir / "native_add.c"), "-o", str(cdir / "cbin")], cwd=cdir)
        assert r.returncode == 0 and "[wky] cc:" in r.stderr and "[wky] companion up-to-date:" not in r.stderr, r.stderr

        # `--emit-ir` must not drop an executable next to the source file
        irdir = td / "ir_iso"
        irdir.mkdir()
        irsrc = irdir / "only_ir.wky"
        irsrc.write_text("pub fn i32 main() { return 0; }\n")
        r = run_cmd([wky, "build", "--emit-ir", str(td / "out_ir.ll"), str(irsrc)], cwd=td)
        assert r.returncode == 0 and (td / "out_ir.ll").exists(), r.stderr
        assert not (irdir / "only_ir").exists(), "should not drop executable next to source"

        # Auto-discover `<stem>.wgen` sidecar, suppressed by `--no-auto`
        gdir = td / "gen_auto"
        gdir.mkdir()
        gsrc = gdir / "prog.wky"
        gsrc.write_text("pub fn i32 main() { return 0; }\n")
        (gdir / "prog.wgen").write_text("// genesis placeholder\n")
        r = run_cmd([wky, "build", "--dry-run", str(gsrc)], cwd=gdir)
        assert r.returncode == 0 and "--genesis-file" in r.stdout, r.stdout
        r = run_cmd([wky, "build", "--dry-run", "--no-auto", str(gsrc)], cwd=gdir)
        assert r.returncode == 0 and "--genesis-file" not in r.stdout, r.stdout

        # Missing `--still` reports clean error; `--still ... --version` works in either order
        r = run_cmd([wky, "--still", still, "--version"], cwd=td)
        assert r.returncode == 0 and "wky " in r.stdout and "still " in r.stdout, r
        r = run_cmd([wky, "build", "--still", "/nonexistent/path/to/still", str(sample)], cwd=td)
        assert r.returncode == 2 and "cannot locate" in r.stderr, r
        print("  [ok] adversarial edge cases (args, spaces, exit codes, dry-run, force, emit-ir, sidecars)")

        # 13. `wky clear` clears all caches, build dirs, stray output.{o,bc,ll}, and custom VC shard dirs safely
        assert "clear" in run_cmd([wky, "--help"], cwd=td).stdout
        r = run_cmd([wky, "clear", "--help"], cwd=td)
        assert r.returncode == 0 and "wky clear" in r.stdout, r
        assert run_cmd([wky, "clear", "--vc-cache-dir"], cwd=td).returncode == 2
        assert run_cmd([wky, "clear", str(td / "does_not_exist")], cwd=td).returncode == 2

        clproj = td / "clearproj"
        assert run_cmd([wky, "init", str(clproj)], cwd=td).returncode == 0
        assert run_cmd([wky, "build"], cwd=clproj, env=cache_env).returncode == 0
        (clproj / "output.o").write_text("obj")
        (clproj / "output.bc").write_text("bc")
        (clproj / "output.ll").write_text("ll")
        sub = clproj / "sub"
        sub.mkdir()
        (sub / "output.o").write_text("subobj")
        (sub / ".wky-cache" / "shards").mkdir(parents=True)
        (sub / ".wky-cache" / "shards" / ("a" * 64 + ".wvc")).write_text("s")
        # Dry-run must list targets without deleting and must not double-list shards under .wky-cache
        r = run_cmd([wky, "clear", "--dry-run", "--vc-cache-dir", str(clproj / ".wky-cache" / "shards")], cwd=sub)
        assert r.returncode == 0, r
        assert str(clproj / ".wky-build") in r.stdout and str(clproj / ".wky-cache") in r.stdout, r.stdout
        assert ".wvc" not in r.stdout, r.stdout
        assert (clproj / ".wky-build").is_dir() and (clproj / ".wky-cache").is_dir() and (clproj / "output.o").exists()
        # Real `wky clear` from subdir clears root + subdir artifacts while keeping source files
        r = run_cmd([wky, "clear", "-v"], cwd=sub)
        assert r.returncode == 0, r
        for gone in (
            clproj / ".wky-build",
            clproj / ".wky-cache",
            clproj / "output.o",
            clproj / "output.bc",
            clproj / "output.ll",
            sub / "output.o",
            sub / ".wky-cache",
        ):
            assert not gone.exists(), f"expected {gone} to be removed"
        assert (clproj / "src" / "main.wky").exists() and (clproj / "wky.toml").exists()

        # No-manifest target directory: cleans target dir (not cwd), preserves dir named output.o
        nom = td / "nomanifest"
        (nom / ".wky-build").mkdir(parents=True)
        (nom / ".wky-cache").mkdir(parents=True)
        (nom / "output.o").mkdir()
        (nom / "output.ll").write_text("ll")
        other_cwd = td / "other_cwd"
        (other_cwd / ".wky-build").mkdir(parents=True)
        r = run_cmd([wky, "clear", str(nom)], cwd=other_cwd)
        assert r.returncode == 0, r
        assert not (nom / ".wky-build").exists() and not (nom / ".wky-cache").exists() and not (nom / "output.ll").exists()
        assert (nom / "output.o").is_dir(), "must not delete a directory named output.o"
        assert (other_cwd / ".wky-build").is_dir(), "must not touch cwd when explicit dir is given"

        # Custom VC cache dir via env var and flag: deletes only shard & tmp shard files
        ext_vc = td / "ext_vc"
        ext_vc.mkdir()
        shard = ext_vc / ("0123456789abcdef" * 4 + ".wvc")
        tmp_shard = ext_vc / ("." + "f" * 64 + ".tmp.7")
        unrelated = ext_vc / "keep.txt"
        shard.write_text("vc")
        tmp_shard.write_text("tmp")
        unrelated.write_text("keep")
        env_vc = dict(os.environ)
        env_vc["WKY_VC_CACHE_DIR"] = str(ext_vc)
        r = run_cmd([wky, "clear", str(nom)], cwd=td, env=env_vc)
        assert r.returncode == 0, r
        assert not shard.exists() and not tmp_shard.exists() and unrelated.exists(), (
            shard.exists(), tmp_shard.exists(), unrelated.exists()
        )
        print("  [ok] wky clear (build, cache, stray outputs, subdir, no-manifest, custom shard dir)")

        # 14. `wky init --impl` strips trailing `-impl` when generating sibling spec path
        for nm, exp_pkg, exp_spec in (
            ("rate-impl", "rate-impl", "../rate-spec/wky.toml"),
            ("rate", "rate-impl", "../rate-spec/wky.toml"),
            ("foo-impl-impl", "foo-impl-impl", "../foo-impl-spec/wky.toml"),
            ("-impl", "-impl-impl", "../-impl-spec/wky.toml"),
        ):
            ip = td / f"impl_{nm}" / nm
            r = run_cmd([wky, "init", "--impl", str(ip)], cwd=td)
            assert r.returncode == 0, (nm, r)
            toml = (ip / "wky.toml").read_text()
            assert f'name = "{exp_pkg}"' in toml and f'spec = "{exp_spec}"' in toml, (nm, toml)
        # Trailing slashes on init --impl
        for nm, exp_pkg, exp_spec in [
            ("slash-impl/", "slash-impl", "../slash-spec/wky.toml"),
            ("mslash-impl///", "mslash-impl", "../mslash-spec/wky.toml"),
            ("nested/foo-impl/", "foo-impl", "../foo-spec/wky.toml"),
        ]:
            r = run_cmd([wky, "init", "--impl", nm], cwd=td)
            assert r.returncode == 0, (nm, r)
            toml = (td / nm.rstrip("/") / "wky.toml").read_text()
            assert f'name = "{exp_pkg}"' in toml and f'spec = "{exp_spec}"' in toml, (nm, toml)
        print("  [ok] wky init --impl spec path generation (including trailing slashes)")

        # Malformed wky.toml rejection with line diagnostics
        for tag, bad_toml, needle in [
            ("unterm_str", '[package]\nname = "bad\n', "unterminated string"),
            ("bad_section", '[package\nname = "ok"\n', "invalid section header"),
            ("no_eq", '[package]\nname\n', "expected 'key = value'"),
            ("empty_val", '[package]\nname = \n', "empty key or value"),
        ]:
            bd = td / f"bad_toml_{tag}"
            bd.mkdir()
            (bd / "wky.toml").write_text(bad_toml)
            (bd / "main.wky").write_text("pub fn i32 main() { return 0; }\n")
            rb = run_cmd([wky, "check", "--no-cache"], cwd=bd)
            assert rb.returncode != 0 and needle in rb.stderr, (tag, rb.returncode, rb.stderr)
        print("  [ok] wky malformed manifest rejection")

        # 15. Default --lean-fallback=auto + --lean-model-cache + override + .proof.lean stamp invalidation
        r = run_cmd([wky, "build", "--dry-run", str(sample)], cwd=td)
        assert r.returncode == 0, r
        assert "--lean-fallback=auto" in r.stdout and "--lean-model-cache" in r.stdout, r.stdout
        r = run_cmd([wky, "build", "--dry-run", "--lean-fallback=off", str(sample)], cwd=td)
        assert r.returncode == 0 and "--lean-fallback=off" in r.stdout, r.stdout
        r = run_cmd([wky, "build", "--dry-run", "--lean-fallback", "require", str(sample)], cwd=td)
        assert r.returncode == 0 and "--lean-fallback=require" in r.stdout, r.stdout
        r = run_cmd([wky, "build", "--dry-run", "--draft", str(sample)], cwd=td)
        assert r.returncode == 0 and "--lean-fallback=off" in r.stdout, r.stdout
        assert run_cmd([wky, "build", "--lean-fallback=bogus", str(sample)], cwd=td).returncode == 2
        if shutil.which("lean"):
            lfdir = td / "lf_proj"
            lfdir.mkdir()
            lfsrc = lfdir / "nested.wky"
            lfsrc.write_text(
                "pub fn i32 mc91_w(i32 n) requires n >= 0 && n <= 1000 ensures return >= 0 && return <= 1000 {\n"
                "    if (n > 100) { return n - 10; }\n"
                "    return mc91_w(mc91_w(n + 11));\n"
                "}\n"
                "pub fn i32 main() { if (mc91_w(99) == 91) { return 0; } return 1; }\n"
            )
            # Without proof file, wky check must fail closed and emit model + stub under .wky-cache/lean_models!
            r_miss = run_cmd([wky, "check", str(lfsrc)], cwd=lfdir)
            assert r_miss.returncode != 0 and "routed to Lean 4" in r_miss.stderr, r_miss.stderr
            assert (lfdir / ".wky-cache" / "lean_models").is_dir()
            # Trivial `: True` proof must be rejected!
            proof_p = lfdir / "nested.proof.lean"
            proof_p.write_text("theorem mc91_w_terminates : True := by trivial\n")
            r_triv = run_cmd([wky, "check", str(lfsrc)], cwd=lfdir)
            assert r_triv.returncode != 0 and "trivial" in r_triv.stderr, r_triv.stderr
            # Mentioning the extracted function is insufficient to prove termination.
            proof_p.write_text(
                "open Whisky.Model\n"
                "theorem mc91_w_terminates : mc91_w 0 0 = mc91_w 0 0 := rfl\n"
            )
            unrelated = run_cmd([wky, "check", str(lfsrc)], cwd=lfdir)
            assert unrelated.returncode != 0 and "Type mismatch" in unrelated.stderr, unrelated.stderr
            # A precondition alone must not leave an unused result binder in Lean.
            lfsrc.write_text(
                "pub fn u64 nested(u64 n) requires n == 0 {\n"
                "    if (n == 0) { return 0; }\n"
                "    return nested(nested(n));\n}\n"
            )
            proof_p.write_text(
                "open Whisky.Model\n"
                "theorem nested_terminates : ∀ (x : BitVec 64), nested_pre x →\n"
                "    ∃ fuel : Nat, nested fuel x ≠ .error .diverge := by\n"
                "  intro x h\n  unfold nested_pre at h\n  subst x\n"
                "  exact ⟨1, by simp [nested]⟩\n"
            )
            bounded = run_cmd([wky, "check", str(lfsrc)], cwd=lfdir)
            assert bounded.returncode == 0 and "nested_terminates" in bounded.stderr, bounded.stderr
            # wky clear removes .wky-cache/lean_models too!
            assert run_cmd([wky, "clear"], cwd=lfdir).returncode == 0
            assert not (lfdir / ".wky-cache").exists()
        print("  [ok] wky --lean-fallback defaults, overrides, fail-closed routing, and lean_models cache clear")

    print("All wky CLI tests passed.")


if __name__ == "__main__":
    main()
