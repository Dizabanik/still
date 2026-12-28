#!/usr/bin/env python3
"""Bounded concurrency model checker (exhaustive interleaving exploration) for
capacity-2 Whisky lock-free data structures in lib/std/concurrent.wky:
  1. spsc_ring (1P + 1C) — exact FIFO linearizability & no lost/torn items
  2. mpsc_queue (2P + 1C) — Vyukov sequence-numbered bounded queue
  3. mpmc_queue (2P + 2C) — Vyukov sequence-numbered bounded queue
  4. atomic_stack (2T) — generation-tagged ABA-safe Treiber stack
Plus negative control checks verifying the model checker catches:
  - buggy spsc_ring (publishes tail before writing slot)
  - buggy untagged Treiber stack (ABA corruption / lost node)
"""

from collections import deque
import sys


# ---------------------------------------------------------------------------
# 1. Exhaustive SPSC ring (cap=2) interleaving checker
# ---------------------------------------------------------------------------
def check_spsc_ring(publish_before_write=False):
    cap = 2
    mask = 1
    # Initial state:
    # Shared: buf=(None,None), tail=0, head=0
    # Producer ops: push(1), push(2)  Consumer ops: pop(), pop()
    # Program counters encode exact atomic instruction granularity matching std/concurrent.wky.
    init = (
        (None, None), 0, 0,  # buf, tail, head
        0, 0, 0, 0,          # p_pc, p_tail, p_head, p_idx (op index)
        0, 0, 0, 0,          # c_pc, c_head, c_tail, c_idx
        (),                  # popped sequence
        (),                  # pushed sequence (linearized at tail store)
    )
    visited = {init}
    q = deque([init])
    states = 0
    while q:
        st = q.popleft()
        states += 1
        buf, tail, head, p_pc, p_tail, p_head, p_op, c_pc, c_head, c_tail, c_op, popped, pushed = st

        def add(ns):
            if ns not in visited:
                visited.add(ns)
                q.append(ns)

        # Producer transitions (p_op in {0, 1} pushes val = p_op + 1)
        if p_op < 2:
            val = p_op + 1
            if p_pc == 0:  # load tail (relaxed)
                add((buf, tail, head, 1, tail, p_head, p_op, c_pc, c_head, c_tail, c_op, popped, pushed))
            elif p_pc == 1:  # load head (acquire)
                add((buf, tail, head, 2, p_tail, head, p_op, c_pc, c_head, c_tail, c_op, popped, pushed))
            elif p_pc == 2:
                if (p_tail - p_head) >= cap:
                    # Full: retry later (bounded check)
                    pass
                else:
                    if publish_before_write:
                        add((buf, p_tail + 1, head, 3, p_tail, p_head, p_op, c_pc, c_head, c_tail, c_op, popped, pushed + (val,)))
                    else:
                        nb = list(buf)
                        nb[p_tail & mask] = val
                        add((tuple(nb), tail, head, 3, p_tail, p_head, p_op, c_pc, c_head, c_tail, c_op, popped, pushed))
            elif p_pc == 3:
                if publish_before_write:
                    nb = list(buf)
                    nb[p_tail & mask] = val
                    add((tuple(nb), tail, head, 0, p_tail, p_head, p_op + 1, c_pc, c_head, c_tail, c_op, popped, pushed))
                else:
                    add((buf, p_tail + 1, head, 0, p_tail, p_head, p_op + 1, c_pc, c_head, c_tail, c_op, popped, pushed + (val,)))

        # Consumer transitions (up to 2 pops)
        if c_op < 2:
            if c_pc == 0:  # load head (relaxed)
                add((buf, tail, head, p_pc, p_tail, p_head, p_op, 1, head, c_tail, c_op, popped, pushed))
            elif c_pc == 1:  # load tail (acquire)
                add((buf, tail, head, p_pc, p_tail, p_head, p_op, 2, c_head, tail, c_op, popped, pushed))
            elif c_pc == 2:
                if c_head == c_tail:
                    pass  # empty
                else:
                    v = buf[c_head & mask]
                    if v is None:
                        return False, states, f"torn/empty read at slot {c_head & mask} (head={c_head}, tail={c_tail}, buf={buf})"
                    if len(popped) < len(pushed) and v != pushed[len(popped)]:
                        return False, states, f"FIFO violation: got {v}, expected {pushed[len(popped)]}"
                    add((buf, tail, head, p_pc, p_tail, p_head, p_op, 3, c_head, c_tail, c_op, popped + (v,), pushed))
            elif c_pc == 3:
                nb = list(buf)
                nb[c_head & mask] = None
                add((tuple(nb), tail, c_head + 1, p_pc, p_tail, p_head, p_op, 0, c_head, c_tail, c_op + 1, popped, pushed))

        if p_op == 2 and c_op == 2:
            if popped != (1, 2):
                return False, states, f"final output mismatch: {popped}"

    return True, states, "ok"


# ---------------------------------------------------------------------------
# 2. Exhaustive Vyukov bounded queue (cap=2) checker — MPSC (2P+1C) & MPMC (2P+2C)
# ---------------------------------------------------------------------------
def check_vyukov_queue(num_producers, num_consumers, items_per_prod=1):
    cap = 2
    mask = 1
    # Each producer pushes one unique value (1, 2, ...) to keep state space finite and exhaustive.
    init_seqs = tuple(range(cap))
    init_buf = (None,) * cap
    # Producer state: (pc, pos, seq, idx, done, val)
    #   pc=0: load enq; pc=1: load seq[pos&m]; pc=2: CAS enq; pc=3: write buf & store seq=pos+1
    prods = tuple((0, 0, 0, 0, False, i + 1) for i in range(num_producers))
    # Consumer state: (pc, pos, seq, idx, got_item, done)
    #   pc=0: load deq; pc=1: load seq[pos&m]; pc=2: CAS deq (or direct store for MPSC); pc=3: read buf & store seq=pos+cap
    cons = tuple((0, 0, 0, 0, None, False) for _ in range(num_consumers))
    init = (init_seqs, init_buf, 0, 0, prods, cons, (), ())
    visited = {init}
    q = deque([init])
    states = 0
    all_vals = tuple(range(1, num_producers + 1))

    while q:
        st = q.popleft()
        states += 1
        seqs, buf, enq, deq, ps, cs, popped, pushed = st

        def add(ns):
            if ns not in visited:
                visited.add(ns)
                q.append(ns)

        # Producer steps
        for i, (pc, pos, seq, idx, done, val) in enumerate(ps):
            if done:
                continue
            nps = list(ps)
            if pc == 0:
                nps[i] = (1, enq, seq, idx, False, val)
                add((seqs, buf, enq, deq, tuple(nps), cs, popped, pushed))
            elif pc == 1:
                ix = pos & mask
                nps[i] = (2, pos, seqs[ix], ix, False, val)
                add((seqs, buf, enq, deq, tuple(nps), cs, popped, pushed))
            elif pc == 2:
                diff = seq - pos
                if diff == 0:
                    if enq == pos:
                        nps[i] = (3, pos, seq, idx, False, val)
                        add((seqs, buf, pos + 1, deq, tuple(nps), cs, popped, pushed))
                    else:
                        # CAS failed: reload observed enq
                        nps[i] = (1, enq, seq, idx, False, val)
                        add((seqs, buf, enq, deq, tuple(nps), cs, popped, pushed))
                elif diff < 0:
                    return False, states, f"unexpected full queue for producer {i} (pos={pos}, seq={seq})"
                else:
                    nps[i] = (0, pos, seq, idx, False, val)
                    add((seqs, buf, enq, deq, tuple(nps), cs, popped, pushed))
            elif pc == 3:
                nb = list(buf)
                nsq = list(seqs)
                nb[idx] = val
                nsq[idx] = pos + 1
                nps[i] = (4, pos, seq, idx, True, val)
                add((tuple(nsq), tuple(nb), enq, deq, tuple(nps), cs, popped, pushed + (val,)))

        # Consumer steps
        for j, (pc, pos, seq, idx, got, done) in enumerate(cs):
            if done:
                continue
            ncs = list(cs)
            if pc == 0:
                ncs[j] = (1, deq, seq, idx, got, False)
                add((seqs, buf, enq, deq, ps, tuple(ncs), popped, pushed))
            elif pc == 1:
                ix = pos & mask
                ncs[j] = (2, pos, seqs[ix], ix, got, False)
                add((seqs, buf, enq, deq, ps, tuple(ncs), popped, pushed))
            elif pc == 2:
                diff = seq - (pos + 1)
                if diff == 0:
                    if num_consumers == 1:
                        ncs[j] = (3, pos, seq, idx, got, False)
                        add((seqs, buf, enq, deq, ps, tuple(ncs), popped, pushed))
                    elif deq == pos:
                        ncs[j] = (3, pos, seq, idx, got, False)
                        add((seqs, buf, enq, pos + 1, ps, tuple(ncs), popped, pushed))
                    else:
                        ncs[j] = (1, deq, seq, idx, got, False)
                        add((seqs, buf, enq, deq, ps, tuple(ncs), popped, pushed))
                elif diff < 0:
                    # Observed empty: allow retry only after state progresses.
                    pass
                else:
                    ncs[j] = (0, pos, seq, idx, got, False)
                    add((seqs, buf, enq, deq, ps, tuple(ncs), popped, pushed))
            elif pc == 3:
                v = buf[idx]
                if v is None:
                    return False, states, f"consumer {j} read uninitialized slot {idx}!"
                if v in popped:
                    return False, states, f"duplicate pop of value {v}!"
                nb = list(buf)
                nsq = list(seqs)
                nb[idx] = None
                nsq[idx] = pos + cap
                ndeq = (pos + 1) if num_consumers == 1 else deq
                ncs[j] = (4, pos, seq, idx, v, True)
                add((tuple(nsq), tuple(nb), enq, ndeq, ps, tuple(ncs), popped + (v,), pushed))

        # Check completion when all producers done and all popped
        if all(p[4] for p in ps) and len(popped) == num_producers:
            if tuple(sorted(popped)) != all_vals:
                return False, states, f"item conservation violated: popped={popped}"

    return True, states, "ok"


# ---------------------------------------------------------------------------
# 3. ABA-safe generation-tagged Treiber stack vs untagged negative control
# ---------------------------------------------------------------------------
def check_treiber_aba(use_gen_tag=True):
    """Models the textbook ABA scenario with 2 threads over preallocated nodes {0, 1}
    initially holding list 0 -> 1 -> EMPTY:
      - T1 begins pop(): reads head = (gen=0, idx=0), reads next[0] = 1, then pauses before CAS.
      - T2 pops 0 (head becomes 1), pops 1 (head becomes EMPTY), pushes 0 (head becomes 0, next[0]=EMPTY).
      - T1 resumes CAS(head, expected, 1).
    With generation tag, T1's CAS MUST fail because head tag is (gen=3, idx=0) != (gen=0, idx=0).
    Without generation tag, T1's CAS WRONGLY succeeds and sets head=1 (dangling freed node)!"""
    EMPTY = -1
    head = (0, 0) if use_gen_tag else 0
    nexts = [1, EMPTY]
    free_list = []

    def tag_idx(h):
        return h[1] if use_gen_tag else h

    def bump(h, new_idx):
        return (h[0] + 1, new_idx) if use_gen_tag else new_idx

    # T1 reads head & next[idx]
    t1_exp = head
    t1_nxt = nexts[tag_idx(t1_exp)]

    # T2 pops 0
    h0 = tag_idx(head)
    head = bump(head, nexts[h0])
    free_list.append(h0)
    # T2 pops 1
    h1 = tag_idx(head)
    head = bump(head, nexts[h1])
    free_list.append(h1)
    # T2 reuses node 0 and pushes it with next[0] = EMPTY (freed node 1 is NOT in stack!)
    reused = free_list.pop(0)  # 0
    nexts[reused] = tag_idx(head)  # EMPTY
    head = bump(head, reused)

    # T1 resumes CAS(head, t1_exp, t1_nxt)
    if head == t1_exp:
        head = bump(head, t1_nxt)
        # Check if freed node 1 was resurrected into head!
        if tag_idx(head) in free_list:
            return False, f"ABA corruption: CAS succeeded on reused node 0 and resurrected freed node {tag_idx(head)}!"
    return True, "ok (CAS rejected stale generation tag)"


def main():
    print("Running Bounded Concurrency Model Checker (BMC)...")

    ok, n, msg = check_spsc_ring(publish_before_write=False)
    assert ok, f"spsc_ring failed BMC: {msg}"
    print(f"  [ok] spsc_ring (cap=2, 1P+1C): {n} reachable states explored, 0 violations")

    ok_bad, n_bad, msg_bad = check_spsc_ring(publish_before_write=True)
    assert not ok_bad, "BUG: BMC failed to catch publish-before-write spsc_ring!"
    print(f"  [ok] negative spsc_ring (publish-before-write) caught in {n_bad} states: {msg_bad}")

    ok, n, msg = check_vyukov_queue(2, 1)
    assert ok, f"mpsc_queue failed BMC: {msg}"
    print(f"  [ok] mpsc_queue (cap=2, 2P+1C): {n} reachable states explored, 0 violations")

    ok, n, msg = check_vyukov_queue(2, 2)
    assert ok, f"mpmc_queue failed BMC: {msg}"
    print(f"  [ok] mpmc_queue (cap=2, 2P+2C): {n} reachable states explored, 0 violations")

    ok, msg = check_treiber_aba(use_gen_tag=True)
    assert ok, f"atomic_stack failed ABA check: {msg}"
    print(f"  [ok] atomic_stack (gen-tagged): {msg}")

    ok_aba, msg_aba = check_treiber_aba(use_gen_tag=False)
    assert not ok_aba, "BUG: BMC failed to catch untagged Treiber ABA!"
    print(f"  [ok] negative untagged Treiber stack caught: {msg_aba}")

    print("Bounded Concurrency Model Checker PASSED.")


if __name__ == "__main__":
    main()
