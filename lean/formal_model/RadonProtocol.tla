---------------------------- MODULE RadonProtocol ----------------------------
(* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Formal TLA+ state-machine specification of the 7-qubit Abelian Radon CCZ_2
 * magic-state preparation and parity-syndrome measurement protocol (Fechisin et al. Sec. VI).
 *)

EXTENDS Integers, FiniteSets

CONSTANTS Bits

VARIABLES x0, x1, x2, a01, a02, a12, a012, phaseStep, syndromeOk

Vars == <<x0, x1, x2, a01, a02, a12, a012, phaseStep, syndromeOk>>

Parity(u, v) == (u + v) % 2

Init ==
  /\ x0 \in {0, 1}
  /\ x1 \in {0, 1}
  /\ x2 \in {0, 1}
  /\ a01 = 0 /\ a02 = 0 /\ a12 = 0 /\ a012 = 0
  /\ phaseStep = "INIT"
  /\ syndromeOk = TRUE

EncodeRadonAncillas ==
  /\ phaseStep = "INIT"
  /\ a01' = Parity(x0, x1)
  /\ a02' = Parity(x0, x2)
  /\ a12' = Parity(x1, x2)
  /\ a012' = (x0 + x1 + x2) % 2
  /\ phaseStep' = "ENCODED"
  /\ UNCHANGED <<x0, x1, x2, syndromeOk>>

ApplyOnSiteTLayer ==
  /\ phaseStep = "ENCODED"
  /\ phaseStep' = "PHASED"
  /\ UNCHANGED <<x0, x1, x2, a01, a02, a12, a012, syndromeOk>>

MeasureParities ==
  /\ phaseStep = "PHASED"
  /\ syndromeOk' = (
       (Parity(x0, x1) = a01) /\
       (Parity(x0, x2) = a02) /\
       (Parity(x1, x2) = a12) /\
       (((x0 + x1 + x2) % 2) = a012)
     )
  /\ phaseStep' = "VERIFIED"
  /\ UNCHANGED <<x0, x1, x2, a01, a02, a12, a012>>

Next == EncodeRadonAncillas \/ ApplyOnSiteTLayer \/ MeasureParities \/ UNCHANGED Vars

Spec == Init /\ [][Next]_Vars

(* Safety invariant: whenever the protocol reaches VERIFIED, all 4 Radon parity checks hold and
   the signed on-site T/T^dag phase weight equals 4 * x0 * x1 * x2 (mod 8), i.e., CCZ_2! *)
RadonPhaseWeight == (x0 + x1 + x2 - a01 - a02 - a12 + a012) % 8
Safety ==
  (phaseStep = "VERIFIED") =>
    (syndromeOk /\ (RadonPhaseWeight = (4 * x0 * x1 * x2) % 8))

=============================================================================
