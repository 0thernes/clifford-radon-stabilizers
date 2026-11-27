# Glossary (`docs/glossary.md`)

- **Diagonal Clifford Hierarchy ($\mathcal{C}_d^{(k),\ell}$):** Recursive subgroup of diagonal $\ell$-qudit unitaries whose discrete forward differences $\Delta_v f(x) = f(x+v) - f(x) \pmod 1$ lie in $\mathcal{C}_d^{(k-1),\ell}$, with $\mathcal{C}_d^{(0),\ell}$ consisting of constant phases.
- **$X\mathcal{C}_d^{(k)}$ Stabilizer Code:** Generalized stabilizer code on prime-$p$ qudits whose stabilizer group is a subgroup of $G^{(k),n} = \langle X(\mathbf{v}), \mathcal{C}_d^{(k),n}\rangle$.
- **CGK Lift:** Constructive Newton-binomial phase lift $\tilde{\varphi} \in \mathcal{C}_d^{(L+(p-1)(\ell-1)),\ell}$ satisfying $p^{\ell-1}\tilde{\varphi}(x) \equiv \varphi(x) - \varphi(0) \pmod 1$ (Theorem 1d).
- **Projective Hyperplane Radon Transform ($\mathcal{R}_w f$):** Single-qudit phase obtained by summing $f(y)$ over all $y \in \mathbb{F}_p^\ell$ on the affine hyperplane $w \cdot y \equiv u \pmod p$.
- **Twisted Quantum Double ($\mathcal{D}^\omega(\mathbb{Z}_p^n)$):** 2D topological lattice gauge theory twisted by a group 3-cocycle $\omega \in H^3(\mathbb{Z}_p^n, U(1))$, factored into Type-I, Type-II, and Type-III cocycles.
- **Else–Nayak Boundary Anomaly:** Projective obstruction in $H^3(G, U(1))$ appearing when a 1D global SPT symmetry is restricted to an open segment with boundaries.
- **Quantum Geometric Tensor (QGT):** Hermitian tensor $Q_{ab} = \langle \partial_a \psi | \partial_b \psi \rangle - \langle \partial_a \psi | \psi \rangle \langle \psi | \partial_b \psi \rangle = g_{ab} - \frac{i}{2}\Omega_{ab}$ combining the Fubini–Study metric $g_{ab}$ and Berry curvature $\Omega_{ab}$.
- **Stabilizer Rényi Entropy ($M_\alpha$):** Computable magic monotone $M_\alpha(|\psi\rangle) = \frac{1}{1-\alpha}\log_p(p^{-n}\sum_{P\in\mathcal{P}_n}|\langle\psi|P|\psi\rangle|^{2\alpha})$.
- **Palomar Comparator:** Cryptographically isolated multi-kernel Lean 4 checker verifying that a zero-`sorry` solution matches a challenge contract under strictly permitted axioms.
