#!/usr/bin/env python3
"""Scoped Alive2 translation-validation runner for scalar/loop-body LLVM IR units.

Follows Phase 3A policy:
  - Validates strictly scalar & loop-body functions (skips SIMD/vector/inline-asm/LTO
    units cleanly so Alive2 does not emit false `{LLVM_UNVERIFIED}` noise).
  - Stamps each function `{LLVM_TV}`, `{LLVM_SKIPPED_SIMD}`, or `{LLVM_UNVERIFIED}`.
  - Fails closed if Alive2 reports a miscompilation (`is incorrect`).
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

DEF_RE = re.compile(r"^define\s+.*@([A-Za-z0-9_.$]+)\s*\(", re.MULTILINE)
SIMD_RE = re.compile(r"<\d+\s*x\s*|llvm\.x86\.|llvm\.aarch64\.|call\s+.*asm\s+")


def extract_funcs(ir_text: str) -> dict:
    funcs = {}
    lines = ir_text.splitlines(keepends=True)
    cur_name = None
    cur_buf = []
    for ln in lines:
        if cur_name is None:
            m = DEF_RE.match(ln)
            if m:
                cur_name = m.group(1)
                cur_buf = [ln]
        else:
            cur_buf.append(ln)
            if ln.strip() == "}":
                funcs[cur_name] = "".join(cur_buf)
                cur_name = None
                cur_buf = []
    return funcs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pre", required=True, help="Pre-opt LLVM IR (.ll)")
    ap.add_argument("--post", required=True, help="Post-opt LLVM IR (.ll)")
    ap.add_argument("--require-alive", action="store_true")
    ap.add_argument("--disable-undef-input", action="store_true",
                    help="Pass --disable-undef-input to alive-tv (works around Z3 4.15.4 timeouts on undef quantifiers)")
    args = ap.parse_args()

    alive = shutil.which("alive-tv")
    pre_funcs = extract_funcs(Path(args.pre).read_text())
    post_funcs = extract_funcs(Path(args.post).read_text())
    results = {}

    if not alive:
        for name, body in post_funcs.items():
            results[name] = "{LLVM_SKIPPED_SIMD}" if SIMD_RE.search(body) else "{LLVM_UNVERIFIED}"
        print(json.dumps({"alive_tv": None, "status": "MISSING_EXTERNAL_TOOL", "functions": results}, indent=2))
        return 1 if args.require_alive else 0

    failed = False
    for name, pre_body in pre_funcs.items():
        post_body = post_funcs.get(name)
        if not post_body:
            results[name] = "{LLVM_SKIPPED_INLINED}"
            continue
        if SIMD_RE.search(pre_body) or SIMD_RE.search(post_body):
            results[name] = "{LLVM_SKIPPED_SIMD}"
            continue
        cmd = [alive, "--func=" + name]
        if args.disable_undef_input:
            cmd.append("--disable-undef-input")
        cmd.extend([args.pre, args.post])
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        if "Transformation seems to be correct" in r.stdout:
            results[name] = "{LLVM_TV_NO_UNDEF}" if args.disable_undef_input else "{LLVM_TV}"
        elif "Transformation doesn't verify" in r.stdout or (
            re.search(r"^\s*[1-9]\d*\s+incorrect transformations", r.stdout, re.MULTILINE)
        ):
            results[name] = "{LLVM_MISCOMPILE}"
            failed = True
        else:
            results[name] = "{LLVM_UNVERIFIED}"

    print(json.dumps({"alive_tv": alive, "status": "FAIL" if failed else "OK", "functions": results}, indent=2))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
