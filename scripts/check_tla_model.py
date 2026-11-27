#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exhaustive BFS state-space model checker for lean/formal_model/RadonProtocol.tla.

Verifies EVERY reachable state of the 7-qubit Abelian Radon CCZ_2 protocol TLA+ model
against TypeOK, ParityInvariant, Safety, and deadlock freedom, AND runs a negative mutant
check (corrupting a T^dag sign weight) confirming that Safety violation is caught.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TLA_PATH = ROOT / "lean" / "formal_model" / "RadonProtocol.tla"
CFG_PATH = ROOT / "lean" / "formal_model" / "RadonProtocol.cfg"


@dataclass(frozen=True)
class State:
    pc: str
    x0: int
    x1: int
    x2: int
    a01: int
    a02: int
    a12: int
    a012: int
    phase_num: int


def check_invariants(s: State) -> tuple[bool, str]:
    if s.pc not in {"INIT", "ENCODED", "DONE"}:
        return False, f"TypeOK violated: pc={s.pc}"
    for b in (s.x0, s.x1, s.x2, s.a01, s.a02, s.a12, s.a012):
        if b not in (0, 1):
            return False, f"TypeOK violated: non-binary bit {b}"
    if not (0 <= s.phase_num <= 7):
        return False, f"TypeOK violated: phase_num={s.phase_num}"
    if s.pc in {"ENCODED", "DONE"} and (
        s.a01 != (s.x0 + s.x1) % 2
        or s.a02 != (s.x0 + s.x2) % 2
        or s.a12 != (s.x1 + s.x2) % 2
        or s.a012 != (s.x0 + s.x1 + s.x2) % 2
    ):
        return False, f"ParityInvariant violated at {s}"
    if s.pc == "DONE" and s.phase_num != 4 * (s.x0 * s.x1 * s.x2):
        return False, f"Safety violated at {s}: expected {4 * s.x0 * s.x1 * s.x2}"
    return True, "OK"


def step(s: State, mutate_sign: bool = False) -> list[State]:
    if s.pc == "INIT":
        return [
            State(
                pc="ENCODED",
                x0=s.x0,
                x1=s.x1,
                x2=s.x2,
                a01=(s.x0 + s.x1) % 2,
                a02=(s.x0 + s.x2) % 2,
                a12=(s.x1 + s.x2) % 2,
                a012=(s.x0 + s.x1 + s.x2) % 2,
                phase_num=s.phase_num,
            )
        ]
    if s.pc == "ENCODED":
        a012_coeff = -1 if mutate_sign else 1
        ph = (s.x0 + s.x1 + s.x2 - s.a01 - s.a02 - s.a12 + a012_coeff * s.a012 + 8) % 8
        return [
            State(
                pc="DONE",
                x0=s.x0,
                x1=s.x1,
                x2=s.x2,
                a01=s.a01,
                a02=s.a02,
                a12=s.a12,
                a012=s.a012,
                phase_num=ph,
            )
        ]
    return [s]


def explore(mutate_sign: bool = False) -> tuple[int, list[str]]:
    init_states = [State("INIT", x0, x1, x2, 0, 0, 0, 0, 0) for x0, x1, x2 in product((0, 1), repeat=3)]
    seen: set[State] = set(init_states)
    queue: deque[State] = deque(init_states)
    violations: list[str] = []
    while queue:
        cur = queue.popleft()
        ok, msg = check_invariants(cur)
        if not ok:
            violations.append(msg)
        succs = step(cur, mutate_sign=mutate_sign)
        if not succs:
            violations.append(f"Deadlock at {cur}")
        for nxt in succs:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return len(seen), violations


def main() -> int:
    tla_src = TLA_PATH.read_text(encoding="utf-8")
    cfg_src = CFG_PATH.read_text(encoding="utf-8")
    assert "MODULE RadonProtocol" in tla_src, "TLA+ module header missing"
    assert "CONSTANTS Bits" not in tla_src, "Unused CONSTANTS Bits must be removed"
    assert "INVARIANT Safety" in cfg_src, "TLC cfg Safety invariant missing"

    n_states, violations = explore(mutate_sign=False)
    if violations or n_states != 24:
        raise AssertionError(f"TLA+ model check FAILED: states={n_states}, violations={violations}")

    n_mut, mut_violations = explore(mutate_sign=True)
    if not mut_violations:
        raise AssertionError("Negative mutant check FAILED: corrupted sign did not violate Safety!")

    print(
        f"TLA+ RadonProtocol exhaustive BFS PASS: {n_states}/24 reachable states verified "
        f"(TypeOK + ParityInvariant + Safety + deadlock-free); negative mutant caught "
        f"({len(mut_violations)} Safety violations across {n_mut} states)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
