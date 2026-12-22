#!/usr/bin/env bash
# Whisky Lean 4.37.0 `lean-beam` Daemon Wrapper
#
# Reuses warm Lean 4 elaborated module contexts during L0 proof iteration
# (cutting agent `lake build` invocations and wall latency).
#
# SECURITY BOUNDARY:
#   `lean-beam` is strictly an L0 developer/agent inner-loop accelerator.
#   L1/L2 `QED_LEAF` (`still --qed-leaf --qed-tier=L1|L2`) ALWAYS compiles
#   locked read-only `Challenge.lean` and candidate `.lean` fresh inside an
#   isolated temp sandbox and NEVER trusts `lean-beam` in-memory state.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
LEAN_ROOT="${WKY_LEAN_ROOT:-${REPO_ROOT}/lean}"
SESSION_DIR="${WKY_LEAN_BEAM_SESSION_DIR:-${REPO_ROOT}/.wky-cache/lean-beam}"

resolve_lean_bin_dir() {
    if command -v elan >/dev/null 2>&1; then
        local lean_bin
        lean_bin="$(elan which lean 2>/dev/null || true)"
        if [[ -n "${lean_bin}" && -x "$(dirname "${lean_bin}")/lean-beam" ]]; then
            dirname "${lean_bin}"
            return 0
        fi
    fi
    if command -v lean-beam >/dev/null 2>&1; then
        dirname "$(command -v lean-beam)"
        return 0
    fi
    echo "wky_lean_beam: lean-beam binary not found (install Lean 4.37.0 via elan)" >&2
    return 1
}

BIN_DIR="$(resolve_lean_bin_dir)"
LEAN_BEAM="${BIN_DIR}/lean-beam"
LEAN_BEAM_MCP="${BIN_DIR}/lean-beam-mcp"
mkdir -p "${SESSION_DIR}"
chmod 700 "${SESSION_DIR}"

cmd="${1:-help}"
shift || true

is_beam_live() {
    local out
    out="$("${LEAN_BEAM}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" status 2>/dev/null || true)"
    [[ "${out}" == *'"state":"live"'* || "${out}" == *'"state":"running"'* || "${out}" == *'"state":"ready"'* ]]
}

case "${cmd}" in
    serve)
        exec "${LEAN_BEAM}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" serve "$@"
        ;;
    start)
        if is_beam_live; then
            echo "wky_lean_beam: already running (root=${LEAN_ROOT}, session=${SESSION_DIR})"
            exit 0
        fi
        nohup "${LEAN_BEAM}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" serve \
            >"${SESSION_DIR}/serve.log" 2>&1 </dev/null &
        echo $! > "${SESSION_DIR}/serve.pid"
        for _ in $(seq 1 100); do
            if is_beam_live; then
                echo "wky_lean_beam: started pid=$(cat "${SESSION_DIR}/serve.pid") (root=${LEAN_ROOT})"
                exit 0
            fi
            sleep 0.1
        done
        echo "wky_lean_beam: failed to start daemon; status=$("${LEAN_BEAM}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" status 2>&1 || true)" >&2
        cat "${SESSION_DIR}/serve.log" >&2 || true
        exit 1
        ;;
    sync|refresh|save|close|close-save|update|goals|hover|definition|references|document-symbols|todo|stats|status|open-files|stop|doctor)
        exec "${LEAN_BEAM}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" "${cmd}" "$@"
        ;;
    mcp)
        exec "${LEAN_BEAM_MCP}" --root "${LEAN_ROOT}" --session-dir "${SESSION_DIR}" "$@"
        ;;
    *)
        cat <<EOF
Usage: $0 <command> [args...]
  start                Start background lean-beam daemon for ${LEAN_ROOT}
  serve                Run lean-beam daemon in foreground
  sync <file.lean>     Incrementally elaborate & stream diagnostics (warm L0 loop)
  save <file.lean>     Sync + checkpoint workspace module
  goals before|after <file> <ver> <line> <col>
  status | stats | open-files | stop | doctor
  mcp                  Launch lean-beam-mcp server for agent IDE/MCP integration
Environment:
  WKY_LEAN_ROOT              Lean project root (default: ${REPO_ROOT}/lean)
  WKY_LEAN_BEAM_SESSION_DIR  Session dir (default: ${REPO_ROOT}/.wky-cache/lean-beam)
EOF
        ;;
esac
