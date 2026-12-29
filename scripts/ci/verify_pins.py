#!/usr/bin/env python3
"""L1/L2 CI Perimeter & Cryptographic Pin Integrity Verifier.

Runs BEFORE grading any PR or release artifact to verify:
  1. `scripts/verify_tools.lock` pins match `include/still/mir.h` and `lean/lean-toolchain`.
  2. `scripts/wky_lean_env_audit.lean` SHA-256 matches `verify_tools.lock`.
  3. `Cpc.eo` root hash and full 35-file transitive `(include ...)` tree hash match pins
     (whenever `third_party/cvc5/` or `WKY_ETHOS_CPC_SIG` is present, or always under `--strict`).
  4. `third_party/con-agua/{checker.s,pins.bin,main.c}` SHA-256s match pins when present
     (or always under `--require-con-agua`).
  5. `.github/CODEOWNERS` locks all mandatory verification perimeter paths.
"""
import argparse
import hashlib
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_lock(path: Path) -> dict[str, dict[str, str]]:
    data: dict[str, dict[str, str]] = {}
    section = ""
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            section = line[1:-1].strip()
            data.setdefault(section, {})
            continue
        if "=" in line and section:
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip().strip('"')
            data[section][k] = v
    return data


def compute_cpc_tree_hash(cpc_root: Path) -> tuple[str, str, int]:
    cpc_root = cpc_root.resolve()
    cpc_dir = cpc_root.parent
    visited: dict[str, bytes] = {}

    def walk(p: Path):
        rp = p.resolve()
        try:
            rel = rp.relative_to(cpc_dir).as_posix()
        except ValueError as e:
            raise RuntimeError(f"Cpc.eo include escaped directory boundary: {rp}") from e
        if rel in visited:
            return
        raw = rp.read_bytes()
        visited[rel] = raw
        text = raw.decode("utf-8", errors="replace")
        for m in re.finditer(r'\(include\s+"([^"]+)"\)', text):
            inc = (rp.parent / m.group(1)).resolve()
            if not inc.is_file():
                raise RuntimeError(f"missing Cpc.eo transitive include: {inc}")
            walk(inc)

    walk(cpc_root)
    root_hex = hashlib.sha256(cpc_root.read_bytes()).hexdigest()
    tree_h = hashlib.sha256()
    for rel in sorted(visited.keys()):
        fh = hashlib.sha256(visited[rel]).hexdigest()
        tree_h.update(f"{rel}:{fh}\n".encode("utf-8"))
    return root_hex, tree_h.hexdigest(), len(visited)


def main():
    ap = argparse.ArgumentParser(description="Verify Whisky L1/L2 perimeter pins")
    ap.add_argument("--strict", action="store_true", help="Fail if Cpc.eo is absent on disk")
    ap.add_argument("--require-con-agua", action="store_true", help="Fail if third_party/con-agua is absent")
    ap.add_argument("--require-kama", action="store_true", help="Fail if third_party/kama is absent")
    ap.add_argument("--require-abseil", action="store_true", help="Fail if third_party/abseil-cpp is absent")
    args = ap.parse_args()

    lock_path = ROOT / "scripts" / "verify_tools.lock"
    assert lock_path.is_file(), f"missing {lock_path}"
    lock = parse_lock(lock_path)

    # 1. Cross-check mir.h macros vs verify_tools.lock
    mir_h = (ROOT / "include" / "still" / "mir.h").read_text()
    m_sig = re.search(r'#define\s+WKY_CPC_SIG_SHA256\s+"([0-9a-f]{64})"', mir_h)
    m_tree = re.search(r'#define\s+WKY_CPC_TREE_SHA256\s+"([0-9a-f]{64})"', mir_h)
    assert m_sig and m_tree, "missing WKY_CPC_*_SHA256 macros in include/still/mir.h"
    assert m_sig.group(1) == lock["ethos"]["cpc_sig_sha256"], "mir.h vs lock cpc_sig_sha256 mismatch!"
    assert m_tree.group(1) == lock["ethos"]["cpc_tree_sha256"], "mir.h vs lock cpc_tree_sha256 mismatch!"

    # 2. Cross-check lean/lean-toolchain vs verify_tools.lock
    tc = (ROOT / "lean" / "lean-toolchain").read_text().strip()
    assert tc == lock["lean"]["toolchain"], f"lean-toolchain {tc} != lock {lock['lean']['toolchain']}"

    # 3. Verify scripts/wky_lean_env_audit.lean SHA-256
    audit_path = ROOT / lock["whisky-gates"]["lean_env_audit_path"]
    assert audit_path.is_file(), f"missing {audit_path}"
    actual_audit = sha256_file(audit_path)
    expect_audit = lock["whisky-gates"]["lean_env_audit_sha256"]
    assert actual_audit == expect_audit, (
        f"TAMPERED {audit_path}: actual={actual_audit} expected={expect_audit}"
    )

    # 4. Verify CODEOWNERS perimeter locks
    co_path = ROOT / lock["whisky-gates"]["codeowners_path"]
    assert co_path.is_file(), f"missing {co_path}"
    co_text = co_path.read_text()
    required_locks = [
        "*-spec/",
        "/tools/",
        "/scripts/verify_tools.lock",
        "/scripts/wky_lean_env_audit.lean",
        "/retired/wky_vcc/",
        "/.github/workflows/",
        "/.gitmodules",
        "/third_party/",
    ]
    for pat in required_locks:
        assert pat in co_text, f"CODEOWNERS missing mandatory perimeter lock: {pat}"

    # 5. Verify Cpc.eo root + 35-file transitive tree hash
    cpc_env = os.environ.get("WKY_ETHOS_CPC_SIG")
    cpc_path = Path(cpc_env) if cpc_env else (ROOT / lock["ethos"]["cpc_sig"])
    if cpc_path.is_file():
        rhex, thex, fcnt = compute_cpc_tree_hash(cpc_path)
        assert rhex == lock["ethos"]["cpc_sig_sha256"], f"Cpc.eo root tamper: {rhex}"
        assert thex == lock["ethos"]["cpc_tree_sha256"], f"Cpc.eo tree tamper: {thex}"
        assert fcnt == int(lock["ethos"]["cpc_tree_files"]), f"Cpc.eo file count mismatch: {fcnt}"
        cpc_status = f"verified ({fcnt} files, tree={thex[:16]}...)"
    elif args.strict:
        sys.exit(f"FAIL: required Cpc.eo missing at {cpc_path}")
    else:
        cpc_status = "skipped (not present)"

    # 6. Verify con-agua assembly/pins/harness hashes & con-leche commit lock
    ca_lock = lock["con-agua"]
    assert ca_lock["matched_con_leche_commit"] == lock["con-leche"]["commit"], (
        "con-agua matched_con_leche_commit diverged from con-leche pin!"
    )
    ca_dir = ROOT / "third_party" / "con-agua"
    if ca_dir.is_dir():
        for fname, key in [
            ("checker.s", "checker_s_sha256"),
            ("pins.bin", "pins_bin_sha256"),
            ("main.c", "main_c_sha256"),
        ]:
            fp = ca_dir / fname
            assert fp.is_file(), f"missing {fp}"
            ah = sha256_file(fp)
            assert ah == ca_lock[key], f"TAMPERED con-agua/{fname}: actual={ah} expected={ca_lock[key]}"
        ca_status = f"verified (commit={ca_lock['commit'][:12]}, checker.s={ca_lock['checker_s_sha256'][:16]}...)"
    elif args.require_con_agua:
        sys.exit(f"FAIL: required third_party/con-agua missing at {ca_dir}")
    else:
        ca_status = "skipped (not present)"

    # 7. Verify Kama submodule header/license hashes when present (or --require-kama)
    kama_lock = lock.get("kama")
    kama_dir = ROOT / "third_party" / "kama"
    if kama_lock and kama_dir.is_dir():
        for fname, key in [
            ("kama.h", "kama_h_sha256"),
            ("kama_conc.h", "kama_conc_h_sha256"),
            ("LICENSE", "license_sha256"),
        ]:
            fp = kama_dir / fname
            assert fp.is_file(), f"missing {fp}"
            ah = sha256_file(fp)
            assert ah == kama_lock[key], f"TAMPERED kama/{fname}: actual={ah} expected={kama_lock[key]}"
        kama_status = f"verified (commit={kama_lock['commit'][:12]}, kama.h={kama_lock['kama_h_sha256'][:16]}...)"
    elif args.require_kama:
        sys.exit(f"FAIL: required third_party/kama missing at {kama_dir}")
    else:
        kama_status = "skipped (not present)"

    # 8. Verify Abseil submodule header/license hashes when present (or --require-abseil)
    absl_lock = lock.get("abseil-cpp")
    absl_dir = ROOT / "third_party" / "abseil-cpp"
    if absl_lock and absl_dir.is_dir():
        for rel, key in [
            ("LICENSE", "license_sha256"),
            ("absl/container/btree_map.h", "btree_map_h_sha256"),
            ("absl/container/btree_set.h", "btree_set_h_sha256"),
            ("absl/container/inlined_vector.h", "inlined_vector_h_sha256"),
        ]:
            fp = absl_dir / rel
            assert fp.is_file(), f"missing {fp}"
            ah = sha256_file(fp)
            assert ah == absl_lock[key], f"TAMPERED abseil-cpp/{rel}: actual={ah} expected={absl_lock[key]}"
        absl_status = f"verified (commit={absl_lock['commit'][:12]}, btree_map.h={absl_lock['btree_map_h_sha256'][:16]}...)"
    elif args.require_abseil:
        sys.exit(f"FAIL: required third_party/abseil-cpp missing at {absl_dir}")
    else:
        absl_status = "skipped (not present)"

    print(
        f"verify_pins: PASS (lock={sha256_file(lock_path)[:16]}..., "
        f"env_audit={actual_audit[:16]}..., cpc={cpc_status}, con_agua={ca_status}, kama={kama_status}, abseil={absl_status}, codeowners=locked)"
    )


if __name__ == "__main__":
    main()
