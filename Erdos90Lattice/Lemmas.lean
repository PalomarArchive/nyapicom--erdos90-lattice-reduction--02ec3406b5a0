module

public import Mathlib

/-!
# Separated sets in balls

Volume packing bounds for `ρ`-separated sets in a finite-dimensional real inner product space,
the count of points in a ball averaged over centres, two counting tools (an integer ratio gap,
no geometric growth under a polynomial bound), the existence of a centre whose ball keeps at
least the volume ratio `(1 - 1/R)^n` of its points when shrunk by `1`, and ordered versus
unordered pairs. Used in `Erdos90Lattice/Proof.lean` and `Solution.lean`.
-/

@[expose] public section

open MeasureTheory Metric Filter
open scoped ENNReal

namespace Erdos90Lattice.Packing

section Packing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Packing bound (volume argument): a finite set whose distinct points are at distance at least
`ρ > 0`, lying in the closed ball `B(c, r)` of an `n`-dimensional real inner product space, has at
most `(2r/ρ + 1)^n` points. Use it to bound the number of lattice points (or any separated points)
in a ball. -/
theorem card_le_of_separated_in_ball {s : Finset E} {ρ r : ℝ} (c : E) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hsep : (s : Set E).Pairwise fun x y => ρ ≤ ‖x - y‖) (hs : ∀ x ∈ s, ‖x - c‖ ≤ r) :
    (s.card : ℝ) ≤ (2 * r / ρ + 1) ^ Module.finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Module.finrank_zero_of_subsingleton, pow_zero]
    exact_mod_cast Finset.card_le_one_of_subsingleton s
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  set a := ρ / 2 with ha_def
  have ha : 0 < a := by positivity
  have hdisj : (s : Set E).PairwiseDisjoint (fun x => ball x a) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy => ?_
    have h1 := hsep hx hy hxy
    rw [mem_ball, dist_eq_norm] at hzx hzy
    have : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  have hsub : (⋃ x ∈ s, ball x a) ⊆ ball c (r + a) := by
    intro z hz
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    have := hs x hx
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < r + a := by linarith
  have hmeas : μ (⋃ x ∈ s, ball x a) = ∑ x ∈ s, μ (ball x a) :=
    measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas] at hle
  simp only [Measure.addHaar_ball μ _ ha.le, Measure.addHaar_ball μ _ (by linarith : (0:ℝ) ≤ r + a),
    Finset.sum_const, nsmul_eq_mul] at hle
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left h0 htop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpow : 0 < a ^ n := by positivity
  have key : (2 * r / ρ + 1) ^ n = (r + a) ^ n / a ^ n := by
    rw [← div_pow]; congr 1; rw [ha_def]; field_simp
  rw [key, le_div_iff₀ hpow]
  exact hle

/-- A set whose distinct points are at distance at least `ρ > 0` (e.g. a lattice) meets every
closed ball `B(c, r)` of a finite-dimensional real inner product space in a finite set. -/
theorem finite_inter_closedBall_of_separated {L : Set E} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : L.Pairwise fun x y => ρ ≤ ‖x - y‖) (c : E) (r : ℝ) :
    {x ∈ L | ‖x - c‖ ≤ r}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h
    (⌊(2 * max r 0 / ρ + 1) ^ Module.finrank ℝ E⌋₊ + 1)
  have hb := card_le_of_separated_in_ball (s := t) c hρ (le_max_right r 0)
    (fun x hx y hy hxy => hL (ht hx).1 (ht hy).1 hxy)
    (fun x hx => (ht hx).2.trans (le_max_left r 0))
  rw [hcard] at hb
  push_cast at hb
  have := Nat.lt_floor_add_one ((2 * max r 0 / ρ + 1) ^ Module.finrank ℝ E)
  linarith

/-- `ballCount L t r`: the number of points of `L` in the closed ball `B(t, r)` (as `Set.ncard`, so
`0` if infinitely many). -/
noncomputable def ballCount (L : Set E) (t : E) (r : ℝ) : ℕ := Set.ncard {x ∈ L | ‖x - t‖ ≤ r}

/-- Packing bound for the count of a `ρ`-separated set in a ball: `ballCount L t r ≤ (2r/ρ + 1)^n`
in an `n`-dimensional real inner product space. -/
theorem ballCount_le {L : Set E} {ρ : ℝ} (hρ : 0 < ρ) (hL : L.Pairwise fun x y => ρ ≤ ‖x - y‖)
    (t : E) {r : ℝ} (hr : 0 ≤ r) :
    (ballCount L t r : ℝ) ≤ (2 * r / ρ + 1) ^ Module.finrank ℝ E := by
  have hfin := finite_inter_closedBall_of_separated hρ hL t r
  rw [ballCount, Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_of_separated_in_ball t hρ hr
    (fun x hx y hy hxy => hL ((hfin.mem_toFinset).1 hx).1 ((hfin.mem_toFinset).1 hy).1 hxy)
    (fun x hx => ((hfin.mem_toFinset).1 hx).2)

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The number of points of a finite set `F` in the closed ball `B(t, r)`, written as a sum over
`x ∈ F` of the indicators of the balls `B(x, r)` evaluated at `t` (to integrate a count over
centres). -/
theorem sum_indicator_closedBall (F : Finset E) (t : E) (r : ℝ) :
    ∑ x ∈ F, (closedBall x r).indicator (1 : E → ℝ≥0∞) t =
      ((F.filter fun x => ‖x - t‖ ≤ r).card : ℝ≥0∞) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmem : t ∈ closedBall x r ↔ ‖x - t‖ ≤ r := by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  by_cases h : ‖x - t‖ ≤ r
  · simp only [h, ↓reduceIte, Set.indicator_of_mem (hmem.2 h)]; rfl
  · simp only [h, ↓reduceIte, Set.indicator_of_notMem (mt hmem.1 h)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral over a set `s` of a finite sum of indicators of closed balls `B(x, r)` is the sum
of the measures `μ (B(x, r) ∩ s)`. -/
theorem setLIntegral_sum_indicator_closedBall (μ : Measure E) (F : Finset E) (s : Set E)
    (r : ℝ) :
    ∫⁻ t in s, ∑ x ∈ F, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ =
      ∑ x ∈ F, μ (closedBall x r ∩ s) := by
  rw [lintegral_finsetSum _ fun x _ => measurable_one.indicator measurableSet_closedBall]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_indicator_one measurableSet_closedBall,
    Measure.restrict_apply measurableSet_closedBall]

/-- Averaging the count over centres, lower bound: for a `ρ`-separated set `L` and a Haar measure
`μ`, `ballCount L 0 (T - r) · μ B(0, r) ≤ ∫_{B(0,T)} ballCount L t r dμ(t)` (every point with
`‖x‖ ≤ T - r` contributes its whole ball). -/
theorem lintegral_ballCount_ge (μ : Measure E) [μ.IsAddHaarMeasure] {L : Set E} {ρ : ℝ}
    (hρ : 0 < ρ) (hL : L.Pairwise fun x y => ρ ≤ ‖x - y‖) {r T : ℝ} :
    (ballCount L 0 (T - r) : ℝ≥0∞) * μ (closedBall 0 r) ≤
      ∫⁻ t in closedBall (0 : E) T, (ballCount L t r : ℝ≥0∞) ∂μ := by
  have hfin := finite_inter_closedBall_of_separated hρ hL 0 (T - r)
  have hpt : ∀ᵐ t ∂μ, t ∈ closedBall (0 : E) T →
      ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ≤
        (ballCount L t r : ℝ≥0∞) := by
    refine ae_of_all _ fun t _ => ?_
    rw [sum_indicator_closedBall]
    norm_cast
    rw [ballCount, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (finite_inter_closedBall_of_separated hρ hL t r)
    intro x hx
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    exact ⟨hx.1.1, hx.2⟩
  calc (ballCount L 0 (T - r) : ℝ≥0∞) * μ (closedBall 0 r)
      = ∑ x ∈ hfin.toFinset, μ (closedBall x r ∩ closedBall 0 T) := by
        rw [ballCount, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.Finite.mem_toFinset] at hx
        have hsub : closedBall x r ⊆ closedBall (0 : E) T := by
          refine closedBall_subset_closedBall' ?_
          rw [dist_zero_right]
          have := hx.2
          rw [sub_zero] at this
          linarith
        rw [Set.inter_eq_left.mpr hsub]
        exact (Measure.addHaar_closedBall_center μ x r).symm
    _ = ∫⁻ t in closedBall (0 : E) T,
          ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ :=
        (setLIntegral_sum_indicator_closedBall μ _ _ r).symm
    _ ≤ _ := setLIntegral_mono_ae' measurableSet_closedBall hpt

/-- Averaging the count over centres, upper bound: for a `ρ`-separated set `L` and a Haar measure
`μ`, `∫_{B(0,T)} ballCount L t r dμ(t) ≤ ballCount L 0 (T + r) · μ B(0, r)` (only points with
`‖x‖ ≤ T + r` contribute, each at most its ball). -/
theorem lintegral_ballCount_le (μ : Measure E) [μ.IsAddHaarMeasure] {L : Set E} {ρ : ℝ}
    (hρ : 0 < ρ) (hL : L.Pairwise fun x y => ρ ≤ ‖x - y‖) {r T : ℝ} :
    ∫⁻ t in closedBall (0 : E) T, (ballCount L t r : ℝ≥0∞) ∂μ ≤
      (ballCount L 0 (T + r) : ℝ≥0∞) * μ (closedBall 0 r) := by
  have hfin := finite_inter_closedBall_of_separated hρ hL 0 (T + r)
  have hpt : ∀ᵐ t ∂μ, t ∈ closedBall (0 : E) T →
      (ballCount L t r : ℝ≥0∞) ≤
        ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t := by
    refine ae_of_all _ fun t ht => ?_
    rw [sum_indicator_closedBall]
    norm_cast
    rw [ballCount, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
    intro x hx
    rw [mem_closedBall, dist_zero_right] at ht
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    rw [sub_zero]
    calc ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ T + r := by linarith [hx.2]
  calc ∫⁻ t in closedBall (0 : E) T, (ballCount L t r : ℝ≥0∞) ∂μ
      ≤ ∫⁻ t in closedBall (0 : E) T,
          ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ :=
        setLIntegral_mono_ae' measurableSet_closedBall hpt
    _ = ∑ x ∈ hfin.toFinset, μ (closedBall x r ∩ closedBall 0 T) :=
        setLIntegral_sum_indicator_closedBall μ _ _ r
    _ ≤ ∑ x ∈ hfin.toFinset, μ (closedBall 0 r) := Finset.sum_le_sum fun x _ =>
        (measure_mono Set.inter_subset_left).trans_eq (Measure.addHaar_closedBall_center μ x r)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ballCount, Set.ncard_eq_toFinset_card _ hfin]

end Packing

/-- Integer ratio gap: for `ℕ`-valued `f, g` on any type with `g` bounded by `M`, `f = 0` where
`g = 0`, and `f t < α · g t` wherever `g t ≥ 1`, a single `β` with `0 ≤ β < α` gives
`f t ≤ β · g t` for all `t` (only finitely many ratios `f/g` occur). Use it to turn a pointwise
strict ratio bound into a uniform one before integrating or iterating. -/
theorem exists_uniform_ratio_lt {X : Type*} {α : ℝ} (hα : 0 < α) {M : ℕ} (f g : X → ℕ)
    (hg : ∀ t, g t ≤ M) (h : ∀ t, 1 ≤ g t → (f t : ℝ) < α * g t)
    (h0 : ∀ t, g t = 0 → f t = 0) :
    ∃ β, 0 ≤ β ∧ β < α ∧ ∀ t, (f t : ℝ) ≤ β * g t := by
  classical
  set S := ((Finset.range (⌈α * M⌉₊ + 1) ×ˢ Finset.range (M + 1)).filter
    fun p : ℕ × ℕ => 1 ≤ p.2 ∧ (p.1 : ℝ) < α * p.2) with hS
  set V : Finset ℝ := insert 0 (S.image fun p => (p.1 : ℝ) / p.2) with hV_def
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  refine ⟨V.max' hV, V.le_max' 0 (Finset.mem_insert_self _ _), ?_, ?_⟩
  · rcases Finset.mem_insert.1 (V.max'_mem hV) with h' | h'
    · rw [h']; exact hα
    · obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 h'
      rw [← hpv]
      have hp' := (Finset.mem_filter.1 hp).2
      have hb : (0 : ℝ) < p.2 := by exact_mod_cast hp'.1
      rw [div_lt_iff₀ hb]; exact hp'.2
  · intro t
    rcases Nat.eq_zero_or_pos (g t) with h' | h'
    · rw [h0 t h', h']; simp
    · have hlt := h t h'
      have hgpos : (0 : ℝ) < g t := by exact_mod_cast h'
      have hmemS : (f t, g t) ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨?_, Nat.lt_succ_of_le (hg t)⟩, h', hlt⟩
        have h1 : (f t : ℝ) < α * M :=
          hlt.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hg t) hα.le)
        have h2 := Nat.le_ceil (α * M)
        have h3 : (f t : ℝ) < ⌈α * M⌉₊ := by linarith
        have h4 : f t < ⌈α * M⌉₊ := by exact_mod_cast h3
        omega
      have hle : (f t : ℝ) / g t ≤ V.max' hV :=
        V.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmemS))
      rwa [div_le_iff₀ hgpos] at hle

/-- No geometric growth under a polynomial bound: an `ℕ`-valued `F` on `ℝ` with `F s₀ ≥ 1`
(`s₀ ≥ 0`), `F s ≤ γ · F (s + a)` for all `s ≥ s₀` (`a > 0`, `0 ≤ γ < 1`) and
`F s ≤ (C s + K)^n` for `s ≥ 0` cannot exist. Use it for contradiction arguments where a count
in growing balls would have to grow exponentially. -/
theorem not_geometric_growth (F : ℝ → ℕ) {s₀ a γ C K : ℝ} {n : ℕ} (hs₀ : 0 ≤ s₀) (ha : 0 < a)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1) (hF₀ : 1 ≤ F s₀)
    (hstep : ∀ s, s₀ ≤ s → (F s : ℝ) ≤ γ * F (s + a))
    (hpoly : ∀ s, 0 ≤ s → (F s : ℝ) ≤ (C * s + K) ^ n) : False := by
  have hind : ∀ k : ℕ, (F s₀ : ℝ) ≤ γ ^ k * F (s₀ + k * a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : s₀ ≤ s₀ + k * a := by
        have : (0 : ℝ) ≤ k * a := by positivity
        linarith
      have h1 := hstep _ hs
      have heq : s₀ + ((k + 1 : ℕ) : ℝ) * a = s₀ + k * a + a := by push_cast; ring
      rw [heq, pow_succ]
      calc (F s₀ : ℝ) ≤ γ ^ k * F (s₀ + k * a) := ih
        _ ≤ γ ^ k * (γ * F (s₀ + k * a + a)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  set D := |C| * (s₀ + a) + |K| with hD
  have hbound : ∀ k : ℕ, 1 ≤ k → 1 ≤ (2 * D) ^ n * ((k : ℝ) ^ n * γ ^ k) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hx : 0 ≤ s₀ + k * a := by positivity
    have h1 : (1 : ℝ) ≤ F s₀ := by exact_mod_cast hF₀
    have e1 : s₀ + k * a ≤ (s₀ + a) * (2 * k) := by nlinarith
    have e2 : |K| ≤ |K| * (2 * k) := by nlinarith [abs_nonneg K]
    have habs : |C * (s₀ + k * a) + K| ≤ 2 * D * k := by
      calc |C * (s₀ + k * a) + K| ≤ |C| * (s₀ + k * a) + |K| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hx]
        _ ≤ |C| * ((s₀ + a) * (2 * k)) + |K| * (2 * k) := by
            linarith [mul_le_mul_of_nonneg_left e1 (abs_nonneg C)]
        _ = 2 * D * k := by rw [hD]; ring
    have hp : (C * (s₀ + k * a) + K) ^ n ≤ (2 * D * k) ^ n :=
      (le_abs_self _).trans ((abs_pow _ n).trans_le (pow_le_pow_left₀ (abs_nonneg _) habs n))
    calc (1 : ℝ) ≤ F s₀ := h1
      _ ≤ γ ^ k * F (s₀ + k * a) := hind k
      _ ≤ γ ^ k * (2 * D * k) ^ n :=
          mul_le_mul_of_nonneg_left ((hpoly _ hx).trans hp) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hlim : Tendsto (fun k : ℕ => (2 * D) ^ n * ((k : ℝ) ^ n * γ ^ k)) atTop (nhds 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one n
      (by rwa [abs_of_nonneg hγ0])).const_mul ((2 * D) ^ n)
    rwa [mul_zero] at this
  obtain ⟨k, hk1, hk2⟩ :=
    ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  exact absurd (hbound k hk2) (not_le.2 hk1)

section GoodCenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A ball with few points near its boundary: for a `ρ`-separated set `L ∋ 0` in an
`n`-dimensional real inner product space and `R > 1`, some centre `t` has `B(t, R)` meeting `L`
and `ballCount L t (R - 1) ≥ (1 - 1/R)^n · ballCount L t R` (the shrunk ball keeps at least the
volume ratio of the points). Proved by averaging the counts over centres. -/
theorem exists_ballCount_shrink_ge {L : Set E} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : L.Pairwise fun x y => ρ ≤ ‖x - y‖) (h0 : (0 : E) ∈ L) {R : ℝ} (hR : 1 < R) :
    ∃ t : E, 1 ≤ ballCount L t R ∧
      (1 - 1 / R) ^ Module.finrank ℝ E * (ballCount L t R : ℝ) ≤ ballCount L t (R - 1) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set n := Module.finrank ℝ E
  set α : ℝ := (1 - 1 / R) ^ n with hα_def
  have hR0 : 0 < R := by linarith
  have hαpos : 0 < α := by
    have : 0 < 1 - 1 / R := by rw [sub_pos, div_lt_one hR0]; exact hR
    positivity
  by_contra hcon
  push Not at hcon
  have hfg : ∀ t, ballCount L t (R - 1) ≤ ballCount L t R := fun t =>
    Set.ncard_le_ncard (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      (finite_inter_closedBall_of_separated hρ hL t R)
  obtain ⟨β, hβ0, hβα, hβ⟩ := exists_uniform_ratio_lt hαpos (M := ⌊(2 * R / ρ + 1) ^ n⌋₊)
    (fun t => ballCount L t (R - 1)) (fun t => ballCount L t R)
    (fun t => Nat.le_floor (ballCount_le hρ hL t hR0.le))
    (fun t ht => hcon t ht)
    (fun t ht => Nat.eq_zero_of_le_zero (ht ▸ hfg t))
  set μ : Measure E := Measure.addHaar with hμ
  have hc0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hctop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hstep : ∀ s : ℝ, 0 ≤ s →
      (ballCount L 0 s : ℝ) ≤ β / α * ballCount L 0 (s + (2 * R - 1)) := by
    intro s hs
    have hge := lintegral_ballCount_ge μ hρ hL (r := R - 1) (T := s + (R - 1))
    have hle := lintegral_ballCount_le μ hρ hL (r := R) (T := s + (R - 1))
    rw [add_sub_cancel_right] at hge
    rw [show s + (R - 1) + R = s + (2 * R - 1) by ring] at hle
    have hmid : ∫⁻ t in closedBall (0 : E) (s + (R - 1)), (ballCount L t (R - 1) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal β *
          ∫⁻ t in closedBall (0 : E) (s + (R - 1)), (ballCount L t R : ℝ≥0∞) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun t => ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hβ0]
      exact ENNReal.ofReal_le_ofReal (hβ t)
    have key := hge.trans (hmid.trans (mul_le_mul_right hle _))
    rw [Measure.addHaar_closedBall μ _ (by linarith : (0 : ℝ) ≤ R - 1),
      Measure.addHaar_closedBall μ _ hR0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hβ0, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_le_mul_iff_left hc0 hctop,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
    have hαR : α * R ^ n = (R - 1) ^ n := by
      rw [hα_def, ← mul_pow]; congr 1; field_simp
    have hRn : 0 < R ^ n := by positivity
    have h2 : (ballCount L 0 s : ℝ) * α ≤ β * ballCount L 0 (s + (2 * R - 1)) := by
      refine le_of_mul_le_mul_right ?_ hRn
      calc (ballCount L 0 s : ℝ) * α * R ^ n = ballCount L 0 s * (R - 1) ^ n := by
            rw [← hαR]; ring
        _ ≤ β * ballCount L 0 (s + (2 * R - 1)) * R ^ n := key
    rw [div_mul_eq_mul_div, le_div_iff₀ hαpos]
    exact h2
  refine not_geometric_growth (ballCount L 0) (s₀ := 0) (a := 2 * R - 1) (γ := β / α)
    (C := 2 / ρ) (K := 1) (n := n) le_rfl (by linarith) (div_nonneg hβ0 hαpos.le)
    ((div_lt_one hαpos).2 hβα) ?_ hstep ?_
  · exact (Set.ncard_pos (finite_inter_closedBall_of_separated hρ hL 0 0)).2 ⟨0, h0, by simp⟩
  · intro s hs
    have := ballCount_le hρ hL (0 : E) hs
    rwa [show 2 * s / ρ = 2 / ρ * s by ring] at this

end GoodCenter

/-- Ordered versus unordered pairs: for a symmetric relation `r` on a finite set `s`, the ordered
pairs `(x, y) ∈ s × s` with `r x y` are at most twice the unordered pairs `{x, y} ∈ s.sym2` with
`r` (read through `Sym2.out`). Use it to pass from counting ordered unit-distance pairs to
`unitDistNum`-style counts over `Sym2`. -/
theorem card_filter_product_le_two_mul_card_sym2 {X : Type*} [DecidableEq X] (s : Finset X)
    (r : X → X → Prop) [DecidableRel r] (hr : ∀ x y, r x y → r y x) :
    (Finset.filter (fun p : X × X => r p.1 p.2) (s ×ˢ s)).card ≤
      2 * (s.sym2.filter fun z => r z.out.1 z.out.2).card := by
  set P := Finset.filter (fun p : X × X => r p.1 p.2) (s ×ˢ s)
  set f : X × X → Sym2 X := fun p => s(p.1, p.2) with hf
  have hout : ∀ (z : Sym2 X) (p : X × X), f p = z → p = z.out ∨ p = z.out.swap := by
    intro z p hp
    have h := hp.trans (Sym2.mk_fst_out_snd_out z).symm
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  have hfib : ∀ z ∈ P.image f, (P.filter fun p => f p = z).card ≤ 2 := by
    intro z _
    refine (Finset.card_le_card (t := {z.out, z.out.swap}) fun p hp => ?_).trans
      Finset.card_le_two
    rcases hout z p (Finset.mem_filter.1 hp).2 with h | h <;> simp [h]
  refine (Finset.card_le_mul_card_image (f := f) P 2 hfib).trans (Nat.mul_le_mul_left 2 ?_)
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  rw [Finset.mem_product] at hp1
  refine Finset.mem_filter.2 ⟨Finset.mk_mem_sym2_iff.2 hp1, ?_⟩
  rcases hout _ p rfl with h | h
  · rw [← h]; exact hp2
  · rw [← Prod.swap_swap (Quot.out _), ← h]; exact hr _ _ hp2

end Erdos90Lattice.Packing
