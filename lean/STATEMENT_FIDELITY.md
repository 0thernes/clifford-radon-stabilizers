# Statement-Fidelity Audit (`lean/STATEMENT_FIDELITY.md`)

This document provides a line-by-line **Statement-Fidelity Table** (Defensible Independent AI Research Playbook v1.3, Pass 10) comparing every Lean 4.35.0 formal declaration in `lean/Challenge.lean` and `lean/PalomarSolution.lean` against its literal mathematical claim in `paper/main.tex` and Fechisin et al. (`arXiv:2610.00464v1`), together with an explicit disclosure of every mathematical bridge step that lives outside the Lean kernel.

---

## 1. Core Formal Representation & Explicit Scope Bridges

| Mathematical Concept | Lean 4 Representation (`lean/CliffordRadon/Basic.lean`) | Exact Fidelity & Bridge Boundary |
| :--- | :--- | :--- |
| Diagonal unitaries mod global phase (`U(1)`) | `QPhase` (`num : Int`, `den : Nat`, `den_pos : den > 0`) quotiented by `QPhase.EqMod1` ($\mathbb{Q}/\mathbb{Z}$). | Every diagonal Clifford-hierarchy gate on prime-$p$ qudits has strictly rational phase angles in $\frac{1}{p^m}\mathbb{Z}/\mathbb{Z} \subset \mathbb{Q}/\mathbb{Z}$ (Theorem 1a/1d). Irrational global phases cancel in `delta` and `EqMod1`. |
| Diagonal Clifford hierarchy $\mathcal{C}_d^{(k),\ell}$ | `InDiagClifford p ℓ hp k f`: recursive discrete forward differences (`k = 0`: constant mod 1; `k + 1`: $\forall v, \Delta_v f \in \mathcal{C}_d^{(k),\ell}$). | Literal exact algebraic definition of the diagonal Clifford hierarchy modulo global phase (Fechisin et al. Sec. II / Cui–Gottesman–Krishna). |
| Complex Hilbert space amplitude ring $\mathbb{C}$ in stabilizer actions | Abstract `PhaseRing K` with `zero, one, mul, chi : QPhase → K` and `phase_eig_zero` ($\chi(q)\cdot x = x \land q \not\equiv 0 \implies x = 0$). | `OnSiteStabOp.act` and `xcOpAct` are monomial shift-and-phase operators, so they use only the multiplicative monoid-with-zero + character structure (the `add` field of `PhaseRing` is intentionally unused by monomial actions). Non-vacuity with `one ≠ zero` and faithful $\chi$ is machine-checked in `faithfulPhaseRing` (`NonVacuity.lean`), and physical complex Hilbert-space $\mathbb{C}^{p^n}$ agreement is verified in ISO C11 (`d=64, 128, 729`) and Moonlab WASM. |
| Else–Nayak $H^3(\mathbb{Z}_p^m, U(1))$ group cohomology obstruction | Algebraic phase-function vanishing (`T5c`): for $1 \le k \le p - 1$, every $X\mathcal{C}_d^{(k)}$ symmetry has constant orbit sums and its commutator drops to level $k - 1$ with identically vanishing orbit sums. | **Bridge outside Lean:** Identifying the vanishing of the 1D segment-restriction phase anomaly with the triviality of the Type-I/II Else–Nayak cohomology class in $H^3(\mathbb{Z}_p^m, U(1))$ is a standard paper proof (Section 5 of `paper/main.tex`), cross-checked via exhaustive C++23 3-cocycle pentagon verification. |
| Quantum Geometric Tensor $Q_{ab} = \langle\partial_a\psi|\partial_b\psi\rangle - \langle\partial_a\psi|\psi\rangle\langle\psi|\partial_b\psi\rangle$ | `radonQGT` in `QComplex` ($\mathbb{Q}[i]$) after analytic differentiation $\partial_a|\psi(\theta)\rangle = 2\pi i h_a |\psi(\theta)\rangle$ and factoring $(2\pi)^2$. | **Bridge outside Lean:** Analytic real differentiation $\partial_a e^{2\pi i \sum_c \theta_c h_c(x)} = 2\pi i h_a(x) e^{2\pi i \sum_c \theta_c h_c(x)}$ over $\mathbb{R}/\mathbb{C}$ is proved on paper and independently cross-checked to $< 10^{-15}$ by QGTL (`diffgeo_compute_fubini_study`, `diffgeo_compute_berry_curvature`) and native Eshkol LLVM AD. |
| Stabilizer Rényi Entropy $M_\alpha(|\psi\rangle) = \frac{1}{1-\alpha}\log_p\!\big(p^{-n}\sum_P |\langle\psi|P|\psi\rangle|^{2\alpha}\big)$ | `weyl_moment_lift_invariance` (`T6c`) proves exact $p^m$-rescaling of summed moments over any `MomentRing K M` (inhabited by faithful-character $\mathbb{Z}[\mathbb{Q}/\mathbb{Z}]$ witness `faithfulMomentRing`). | **Bridge outside Lean:** Taking $\frac{1}{1-\alpha}\log_p(p^{-(n+m)} \cdot p^m \Sigma) = \frac{1}{1-\alpha}\log_p(p^{-n}\Sigma)$ over $\mathbb{R}$ is a 1-line real-logarithm identity proved on paper and cross-checked in ISO C11 (3q/4q/5q), Moonlab WASM (3q/4q), and Eshkol AD ($M_2 = \log_2(32/11)$). |

---

## 2. Theorem-by-Theorem Statement-Fidelity Table (23 Palomar Targets)

| Target ID | Lean Identifier (`Challenge.lean` / `PalomarSolution.lean`) | Literal Mathematical Statement in `paper/main.tex` | Fidelity Rating |
| :--- | :--- | :--- | :--- |
| `T1a` | `prove_t1a` (`p_mul_level_drop`) | $\varphi \in \mathcal{C}_p^{(K),\ell} \implies p\varphi \in \mathcal{C}_p^{(K-(p-1)),\ell}$ for all primes $p$, $K \ge p - 1$. | **Exact 1:1** |
| `T1b` | `prove_t1b` (`orbit_sum_level_drop`) | $p$-fold orbit sum $\sum_{r=0}^{p-1} f(x+rv)$ drops diagonal level by $p - 1$. | **Exact 1:1** |
| `T1c` | `prove_t1c` (`hyperplane_radon_level_drop`) | Hyperplane Radon transform $\mathcal{R}_w f$ drops level by $(p-1)(\ell-1)$ for all $w \ne 0$. | **Exact 1:1** |
| `T1d` | `prove_t1d` (`cgk_lift_exists`) | Constructive Newton-binomial CGK lift $\tilde{\varphi} \in \mathcal{C}_p^{(L+(p-1)(\ell-1)),\ell}$ with $p^{\ell-1}\tilde{\varphi}(x) \equiv \varphi(x)-\varphi(0)$. | **Exact 1:1** |
| `T2a` | `prove_t2a` (`radon_inversion_identity`) | $\sum_{w \in \mathbb{P}^{\ell-1}(\mathbb{F}_p)} \mathcal{R}_w \tilde{\varphi}(w\cdot x) \equiv p^{\ell-1}\tilde{\varphi}(x) + \frac{p^{\ell-1}-1}{p-1}\sum_y \tilde{\varphi}(y)$. | **Exact 1:1** |
| `T2b` | `prove_t2b` (`conjecture_B5_eq119`) | Conjecture B.5 Eq. (119) of `arXiv:2610.00464v1` universally for all primes $p$, $\ell \ge 1$, $L$, zero affine shifts, $r = \frac{p^\ell-1}{p-1}-\ell$. | **Exact 1:1** |
| `T2c` | `prove_t2c` (`conjecture_B5_eq118_abelian`) | Conjecture B.5 Eq. (118) pairwise-commuting on-site level-$k$ stabilizer lift over any `PhaseRing`, with unique $+1$ eigenstate up to scalar. | **Exact 1:1** (monomial `PhaseRing`) |
| `T3a` | `prove_t3a` (`qubit_ccz_wh_parity`) | For $p = 2, \ell \ge 2$, every direction $u \in \mathbb{P}^{\ell-1}(\mathbb{F}_2)$ carries nonzero odd Walsh parity $\implies r_{\mathrm{ab}}(C^{\ell-1}Z) = 2^\ell - 1 - \ell$. | **Exact 1:1** |
| `T3b` | `prove_t3b` (`nonabelian_ccz_6qudit`) | Universal 6-qudit ($r_{\mathrm{nonab}}=3$) non-abelian level-2 stabilizer for $\mathrm{CCZ}_p$ for ALL primes $p$, with unique eigenstate and explicit non-commutation witness (`one ≠ zero`). | **Exact 1:1** (monomial `PhaseRing`) |
| `T3c` | `prove_t3c` (`ccz_mod3_dft_collapse`) | $p \equiv 1 \pmod 3 \implies$ explicit 3-ancilla DFT-3 level-3 decomposition of $\mathrm{CCZ}_p$ ($r_{\mathrm{ab}} \le 3$). | **Exact 1:1** |
| `T3d` | `prove_t3d` (`ccz_mod3_obstruction`) | $p = 3 \lor p \equiv 2 \pmod 3 \implies$ NO 3-ancilla level-3 decomposition of $\mathrm{CCZ}_p$ exists ($r_{\mathrm{ab}} \ge 4$). | **Exact 1:1** |
| `T3e` | `prove_t3e` (`ccz_four_ancilla_upper`) | Universal 4-ancilla upper bound $r_{\mathrm{ab}}(\mathrm{CCZ}_p) \le 4$ for **ALL primes $p$** ($p=2$ binary Walsh–Radon over $\mathbb{Z}/8\mathbb{Z}$, $p=3$ ternary cubic inclusion–exclusion over $\mathbb{Z}/9\mathbb{Z}$, $p \ge 5$ symmetric polarization over $\mathbb{F}_p$). | **Exact 1:1** |
| `T3f` | `prove_t3f` (`ccz_two_ancilla_impossible`) | Universal 2-ancilla impossibility $r_{\mathrm{ab}}(\mathrm{CCZ}_p) \ge 3$ for **ALL primes $p$** (including $p \equiv 1 \pmod 3$), with arbitrary affine shifts $N_b \cdot x + d_b$. | **Exact 1:1** |
| `T3g` | `prove_t3g` (`ccz_mod3_obstruction_affine`) | Extends `T3d` to arbitrary affine ancilla shifts $N_b \cdot x + d_b$ for $p = 3$ and all $p \equiv 2 \pmod 3$. | **Exact 1:1** |
| `T4` | `prove_t4` (`tqd_canonical_exact_level`) | Canonical Type-I TQD tetrahedron phase $\varphi_{\omega_I}(a,b,c) = a\lfloor(b+c)/p\rfloor/p$ lies in $\mathcal{C}_p^{(p+1),3} \setminus \mathcal{C}_p^{(p),3}$. | **Exact 1:1** |
| `T5a` | `prove_t5a` (`exponent_p_collapse`) | For $k \le p - 1$, every $X\mathcal{C}_p^{(k)}$ operator $U$ with a $+1$ eigenstate satisfies $U^p = I$. | **Exact 1:1** |
| `T5b` | `prove_t5b` (`onsite_phase_stripping`) | For $k \le p - 1$, every level-$(k+1)$ phase equals global + on-site linear + $p$-torsion phase. | **Exact 1:1** |
| `T5c` | `prove_t5c` (`else_nayak_typeI_typeII_vanishing`) | For $1 \le k \le p - 1$, orbit sums are constant and commutators drop to $k - 1$ with vanishing orbit sums. | **Algebraic core** ($H^3$ map on paper) |
| `T5d` | `prove_t5d` (`else_nayak_k_eq_p_saturation`) | 1D carry SPT saturates at $k = p$: closed ring orbit sum $= 0$, open segment orbit sum $= (x_{L-1}-x_0)/p$ (nontrivial boundary charge). | **Exact 1:1** |
| `T6a` | `prove_t6a` (`radon_qgt_exact_covariance`) | Deformed Radon QGT in $\mathbb{Q}[i]$ is purely real ($\Omega_{ab} \equiv 0$) and equals uniform covariance. | **Algebraic core** (real $\partial_a$ on paper) |
| `T6b` | `prove_t6b` (`radon_qgt_psd`) | Quadratic form $\sum_{a,b} v_a v_b g_{ab} \ge 0$ for all finite Radon observable families. | **Exact 1:1** |
| `T6c` | `prove_t6c` (`weyl_moment_lift_invariance`) | Affine ancilla lifts rescale summed $2\alpha$ Weyl moments by $p^m$ over any `MomentRing`. | **Algebraic core** ($\log_p$ step on paper) |
| `ALL` | `prove_all_clifford_radon_theorems` | Conjunction of all 22 headline theorems (`T1a`–`T6c`). | **Exact 1:1** |

---

## 3. Explicitly Unformalized / Open Claims (Zero Overclaiming)

- **Claim C6 (2-gon ring $L = 2$ exact level drop to $p - 1$):** Proved algebraically on paper (Remark 5.4) and exhaustively verified by Rust, C++23, and Python (`p ∈ {2, 3, 5}`); tagged `[EXACT-COMP]`, not `[LEAN-6K]`.
- **Claim C8 (Bulk 2D Topological Phase Conjecture V.4 of Fechisin et al.):** Explicitly marked `[OPEN]`. Proving that no alternative 2D lattice Hamiltonian in the same gapped topological phase as $\mathcal{D}^{\omega_I}(\mathbb{Z}_p^n)$ admits $k < p$ under arbitrary finite-depth local unitaries remains an open research problem.
