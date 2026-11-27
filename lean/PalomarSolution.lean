module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Comparator Solution (`PalomarSolution.lean`)

Complete zero-`sorry` implementation discharging all 20 Palomar Comparator targets
(`T1a`–`T6c` + `ALL`) directly from `Solution.lean`, verified across all 6 independent
Lean 4.35.0 kernels via `lake comparator --config comparator.json --paranoid`.
-/

namespace CliffordRadon.Palomar

open Challenge

public theorem prove_t1a : T1aStmt := Solution.prove_t1a
public theorem prove_t1b : T1bStmt := Solution.prove_t1b
public theorem prove_t1c : T1cStmt := Solution.prove_t1c
public theorem prove_t1d : T1dStmt := Solution.prove_t1d
public theorem prove_t2a : T2aStmt := Solution.prove_t2a
public theorem prove_t2b : T2bStmt := Solution.prove_t2b
public theorem prove_t2c : T2cStmt := Solution.prove_t2c
public theorem prove_t3a : T3aStmt := Solution.prove_t3a
public theorem prove_t3b : T3bStmt := Solution.prove_t3b
public theorem prove_t3c : T3cStmt := Solution.prove_t3c
public theorem prove_t3d : T3dStmt := Solution.prove_t3d
public theorem prove_t3e : T3eStmt := Solution.prove_t3e
public theorem prove_t3f : T3fStmt := Solution.prove_t3f
public theorem prove_t3g : T3gStmt := Solution.prove_t3g
public theorem prove_t4  : T4Stmt  := Solution.prove_t4
public theorem prove_t5a : T5aStmt := Solution.prove_t5a
public theorem prove_t5b : T5bStmt := Solution.prove_t5b
public theorem prove_t5c : T5cStmt := Solution.prove_t5c
public theorem prove_t5d : T5dStmt := Solution.prove_t5d
public theorem prove_t6a : T6aStmt := Solution.prove_t6a
public theorem prove_t6b : T6bStmt := Solution.prove_t6b
public theorem prove_t6c : T6cStmt := Solution.prove_t6c
public theorem prove_all_clifford_radon_theorems : AllCliffordRadonTheoremsStmt :=
  Solution.prove_all_clifford_radon_theorems

end CliffordRadon.Palomar
