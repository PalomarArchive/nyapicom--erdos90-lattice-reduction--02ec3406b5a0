module

public import Erdos90Lattice

/-!
# Proof of the statement in `Challenge.lean`
-/

public section

open MeasureTheory Metric Filter EuclideanGeometry Erdos90Lattice.Packing
open scoped ENNReal

namespace Erdos90Lattice

/-- **Sawin's Lemma 2** (arXiv:2605.20579). Some centre `t` has `B(t, R)` meeting `Λ` and
`#(Λ ∩ B(t, R - 1)) ≥ (1 - 1/R)^{2d} · #(Λ ∩ B(t, R))` (`exists_ballCount_shrink_ge`); take
`U = π(Λ ∩ B(t, R))`. The packing bound (`ballCount_le`) gives `#U ≤ (2R/ρ + 1)^{2d}`, and each
`(x, v)` with `x ∈ Λ ∩ B(t, R - 1)`, `v ∈ S` gives the ordered unit pair `(π x, π (x + v))` in
`U`, injectively, so `#S · #(Λ ∩ B(t, R - 1)) ≤ 2 · unitDistNum U`
(`card_ordered_unit_pairs_le`). -/
theorem sawin_lattice_reduction (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d)))) (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ ℝ²) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset ℝ², 0 < U.card ∧
      (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
  classical
  set E := EuclideanSpace ℝ (Fin (2*d))
  set L : Set E := (Λ : Set E)
  have hfr : Module.finrank ℝ E = 2 * d := finrank_euclideanSpace_fin
  have hsep : L.Pairwise fun x y => ρ ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    have := hΛ ⟨x - y, Λ.sub_mem hx hy⟩
      (fun h => hxy (sub_eq_zero.1 (congrArg Subtype.val h)))
    exact this
  obtain ⟨t, ht1, htα⟩ := exists_ballCount_shrink_ge hρ hsep (Λ.zero_mem) hR
  rw [hfr] at htα
  -- the points of `Λ` in a ball around `t`
  have hball : ∀ r : ℝ, ∃ A : Finset Λ, (∀ x : Λ, x ∈ A ↔ ‖(x : E) - t‖ ≤ r) ∧
      A.card = ballCount L t r := by
    intro r
    have hfin := finite_inter_closedBall_of_separated hρ hsep t r
    have hpre := Set.Finite.preimage (f := ((↑) : Λ → E)) Subtype.val_injective.injOn hfin
    refine ⟨hpre.toFinset, fun x => ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    · rw [← Set.ncard_eq_toFinset_card _ hpre,
        Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
      · rfl
      · intro x hx
        exact ⟨⟨x, hx.1⟩, rfl⟩
  obtain ⟨A, hA, hAc⟩ := hball R
  obtain ⟨B, hB, hBc⟩ := hball (R - 1)
  have hUc : (A.image π).card = A.card := Finset.card_image_of_injective _ hπ
  refine ⟨A.image π, ?_, ?_, ?_⟩
  · rw [hUc, hAc]; exact ht1
  · rw [hUc, hAc]; exact (ballCount_le hρ hsep t (by linarith)).trans_eq (by rw [hfr])
  · have hpairs : B.card * S.card ≤
        (Finset.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)
          (A.image π ×ˢ A.image π)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun q : Λ × Λ => (π q.1, π (q.1 + q.2)))
        (fun q hq => ?_) (fun q hq q' hq' h => ?_)
      · rw [Finset.mem_coe, Finset.mem_product] at hq
        have hx := (hB q.1).1 hq.1
        have hv := hS_norm q.2 hq.2
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ ((hA _).2 (by linarith)),
            Finset.mem_image_of_mem _ ((hA _).2 ?_)⟩, ?_⟩
        · rw [Submodule.coe_add]
          calc ‖(q.1 : E) + q.2 - t‖ = ‖((q.1 : E) - t) + q.2‖ := by congr 1; abel
            _ ≤ ‖(q.1 : E) - t‖ + ‖(q.2 : E)‖ := norm_add_le _ _
            _ ≤ R := by linarith
        · show dist (π q.1) (π (q.1 + q.2)) = 1
          rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg, hS_proj q.2 hq.2]
      · simp only [Prod.mk.injEq] at h
        have h1 := hπ h.1
        have h2 := hπ h.2
        rw [h1] at h2
        exact Prod.ext h1 (add_left_cancel h2)
    have hP := card_ordered_unit_pairs_le (A.image π)
    have hpairsR : (B.card : ℝ) * S.card ≤ 2 * (unitDistNum (A.image π) : ℝ) := by
      exact_mod_cast hpairs.trans hP
    rw [hUc]
    rw [← hAc, ← hBc] at htα
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htα hS0]

end Erdos90Lattice
