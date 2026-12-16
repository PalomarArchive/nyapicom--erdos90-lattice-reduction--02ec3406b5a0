module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym

/-!
# Erdős Problem 90: Sawin's lattice reduction

Sawin's Lemma 2 (*An explicit lower bound for the unit distance problem*, arXiv:2605.20579):
let $d \ge 1$, $R > 1$, let $\Lambda \subseteq \mathbb{R}^{2d}$ be an additive subgroup whose
nonzero vectors have norm at least $\rho > 0$, let $\pi : \Lambda \to \mathbb{R}^2$ be an injective
additive map, and let $S \subseteq \Lambda$ be a finite set with $\|v\| \le 1$ and
$\|\pi v\| = 1$ for $v \in S$. Then some nonempty finite $U \subseteq \mathbb{R}^2$ has
$\#U \le (2R/\rho + 1)^{2d}$ and $(1 - 1/R)^{2d} \, \#S \, \#U \le 2 \, u(U)$, where $u(U)$ is
the number of unordered pairs of points of $U$ at distance $1$.

The statement is `Erdos90.sawin_lattice_reduction` of google-deepmind/formal-conjectures, with
that repository's `unitDistNum` and notation `ℝ²` repeated below so that it depends on Mathlib
only.
-/

@[expose] public section

open scoped Finset

/-- The plane `ℝ²` (notation of formal-conjectures, `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MetricSpace X]

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum (s : Finset X) : ℕ := #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

namespace Erdos90Lattice

open scoped EuclideanGeometry

/-- **Sawin's Lemma 2** (arXiv:2605.20579): for `R > 1`, an additive subgroup `Λ ⊆ ℝ^{2d}` whose
nonzero vectors have norm at least `ρ > 0`, an injective additive `π : Λ → ℝ²` and a finite `S ⊆ Λ` of vectors of norm at most `1` whose
images have norm `1` give a nonempty finite `U ⊆ ℝ²` with `#U ≤ (2R/ρ + 1)^{2d}` and
`(1 - 1/R)^{2d} · #S · #U ≤ 2 · unitDistNum U`. -/
theorem sawin_lattice_reduction
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d))))
    (ρ : ℝ) (hρ : 0 < ρ) (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ ℝ²) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset ℝ², 0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤
        2 * (unitDistNum U : ℝ) := by
  sorry

end Erdos90Lattice
