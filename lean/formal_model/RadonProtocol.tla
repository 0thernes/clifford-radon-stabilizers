---- MODULE RadonProtocol ----
(* SPDX-License-Identifier: Apache-2.0
 * Formal TLA+ state-machine specification of the 7-qubit Abelian Radon CCZ_2
 * preparation and on-site T / T^dag phase-accumulation protocol (Theorems 2b & 3a).
 * Exhaustively model-checked across all reachable states by scripts/check_tla_model.py
 * (and TLC with RadonProtocol.cfg).
 *)
EXTENDS Integers, Sequences

VARIABLES pc, x0, x1, x2, a01, a02, a12, a012, phaseNum

vars == <<pc, x0, x1, x2, a01, a02, a12, a012, phaseNum>>

Init ==
  /\ pc = "INIT"
  /\ x0 \in {0, 1}
  /\ x1 \in {0, 1}
  /\ x2 \in {0, 1}
  /\ a01 = 0 /\ a02 = 0 /\ a12 = 0 /\ a012 = 0
  /\ phaseNum = 0

EncodeCNOT ==
  /\ pc = "INIT"
  /\ a01' = (x0 + x1) % 2
  /\ a02' = (x0 + x2) % 2
  /\ a12' = (x1 + x2) % 2
  /\ a012' = (x0 + x1 + x2) % 2
  /\ pc' = "ENCODED"
  /\ UNCHANGED <<x0, x1, x2, phaseNum>>

ApplyOnSiteT ==
  /\ pc = "ENCODED"
  /\ phaseNum' = (x0 + x1 + x2 - a01 - a02 - a12 + a012 + 8) % 8
  /\ pc' = "DONE"
  /\ UNCHANGED <<x0, x1, x2, a01, a02, a12, a012>>

DoneStutter ==
  /\ pc = "DONE"
  /\ UNCHANGED vars

Next == EncodeCNOT \/ ApplyOnSiteT \/ DoneStutter

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ pc \in {"INIT", "ENCODED", "DONE"}
  /\ x0 \in {0, 1} /\ x1 \in {0, 1} /\ x2 \in {0, 1}
  /\ a01 \in {0, 1} /\ a02 \in {0, 1} /\ a12 \in {0, 1} /\ a012 \in {0, 1}
  /\ phaseNum \in 0..7

ParityInvariant ==
  (pc \in {"ENCODED", "DONE"}) =>
    /\ a01 = (x0 + x1) % 2
    /\ a02 = (x0 + x2) % 2
    /\ a12 = (x1 + x2) % 2
    /\ a012 = (x0 + x1 + x2) % 2

Safety ==
  (pc = "DONE") => (phaseNum = 4 * (x0 * x1 * x2))

====
