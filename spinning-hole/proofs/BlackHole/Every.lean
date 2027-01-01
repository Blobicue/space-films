import BlackHole.Any

/-!
That there are rings without end round every round hole where light can go round, and that they close in on the edge of its dark. `Any.lean` tells how fast
they thin out and takes this for granted; here it is proved, so nothing is left to take for granted but the shape of the hill.

The angle that light turns by on its way changes without a jump as the place where it turns back moves (`way_continuous`), and grows beyond all
bounds as that comes near the top (`way_endless`). So every angle that is large enough is turned by somewhere (`every_angle`), and it can only grow
without end if the place comes as near to the top as one likes (`closes_in`). Both together are `rings_every`, and for a hole with a charge, with the
number written out, `rings_charged`.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- An angle that grows without end is only turned by nearer and nearer to the top. -/
theorem closes_in {F : ℝ → ℝ} {δ : ℝ} (hc : ContinuousOn F (Ioc 0 δ)) {z : ℕ → ℝ} (hz : ∀ k, z k ∈ Ioc 0 δ)
    (h : Tendsto (fun k => F (z k)) atTop atTop) : Tendsto z atTop (𝓝 0) := by
  refine (tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun k => ha.trans (hz k).1, fun ε hε => ?_⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ε) (b := δ)).bddAbove_image (hc.mono fun x hx => ⟨hε.trans_le hx.1, hx.2⟩)
  filter_upwards [h.eventually (eventually_gt_atTop M)] with k hk
  by_contra n
  exact absurd (hM ⟨z k, ⟨not_lt.mp n, (hz k).2⟩, rfl⟩) (not_le.mpr hk)

/-- What grows beyond all bounds without a jump gets to every value that is large enough. -/
theorem gets_there {F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn F (Ioc 0 δ)) (h : Tendsto F (𝓝[>] 0) atTop) {φ : ℝ} (hφ : F δ ≤ φ) :
    ∃ z ∈ Ioc 0 δ, F z = φ := by
  have big := h.eventually (eventually_ge_atTop φ)
  have small : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := ((big.and small).and self_mem_nhdsWithin).exists
  have a0 : 0 < a := h3
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' h2.le (hc.mono fun z hz => ⟨a0.trans_le hz.1, hz.2⟩) ⟨hφ, h1⟩
  exact ⟨z, ⟨a0.trans_le hz.1, hz.2⟩, e⟩

/-- The angle that light turns by on its whole way from `us` to `ue`, if it turns back at `m`. -/
noncomputable def way (V : ℝ → ℝ) (us ue m : ℝ) : ℝ := sweep V m √(m - us) + sweep V m √(m - ue)

section
variable {V q : ℝ → ℝ} {c L : ℝ} (P : Peak V q c L)
include P

/-- One half of the way changes without a jump, as long as the light turns back near enough to the top, and not at it. -/
theorem Peak.half_continuous : ∃ z₁, 0 < z₁ ∧ z₁ ≤ c ∧ ∀ us z₀, 0 < us → 0 < z₀ → z₀ < z₁ → z₀ < c - us →
    ContinuousAt (fun z => sweep V (c - z) √(c - z - us)) z₀ := by
  obtain ⟨K, z₁, s, z10, zc, s0, K0, far⟩ := P.never_far
  refine ⟨z₁, z10, zc, fun us z₀ hs h0 h1 h2 => ?_⟩
  have Vc := P.smooth
  have q0 := P.at_edge
  -- With the way there counted from 0 to 1, only what is summed up moves, and not where it ends.
  have e : (fun z => sweep V (c - z) √(c - z - us)) = fun z => ∫ t in (0 : ℝ)..1,
      √(c - z - us) * (2 * (√(c - z - us) * t) / √(V (c - z) - V (c - z - (√(c - z - us) * t) ^ 2))) := by
    funext z
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun y => 2 * y / √(V (c - z) - V (c - z - y ^ 2))) √(c - z - us)
    rw [mul_zero, mul_one] at this
    rw [intervalIntegral.integral_const_mul]
    exact this.symm
  rw [e]
  have near : ∀ᶠ z in 𝓝 z₀, z₀ / 2 < z ∧ z < z₁ ∧ z < c - us :=
    (lt_mem_nhds (by linarith)).and ((gt_mem_nhds h1).and (gt_mem_nhds h2))
  have inside : ∀ z t, z < c - us → 0 < z → 0 < t → t ≤ 1 → 0 < √(c - z - us) * t ∧ z + (√(c - z - us) * t) ^ 2 ≤ c := by
    intro z t a b t0 t1
    have r : 0 < c - z - us := by linarith
    refine ⟨mul_pos (sqrt_pos.mpr r) t0, ?_⟩
    rw [mul_pow, sq_sqrt r.le]
    have : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
    have : (c - z - us) * t ^ 2 ≤ (c - z - us) * 1 := mul_le_mul_of_nonneg_left this r.le
    linarith
  refine continuousAt_of_dominated_interval (bound := fun _ => √c * (K + 2 / √(q c * z₀))) ?_ ?_ (by simp) ?_
  · refine Eventually.of_forall fun z => ?_
    have m : Measurable fun t : ℝ => √(c - z - us) * t := by fun_prop
    exact (((P.measurable (c - z)).comp m).const_mul _).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have z0 : 0 < z := by linarith [h.1]
    obtain ⟨y0, yc⟩ := inside z t h.2.2 z0 ht.1 ht.2
    set y := √(c - z - us) * t with hy
    have a := (far z y z0 h.2.1.le y0 yc).1
    have b : 2 / √(q c * (2 * z + y ^ 2)) ≤ 2 / √(q c * z₀) := by
      refine div_le_div_of_nonneg_left two_pos.le (sqrt_pos.mpr (mul_pos q0 h0)) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ q0.le))
      linarith [sq_nonneg y, h.1]
    have b0 : 0 ≤ 2 / √(q c * (2 * z + y ^ 2)) := by positivity
    have d : |2 * y / √(V (c - z) - V (c - z - y ^ 2))| ≤ K + 2 / √(q c * z₀) := by
      have g := abs_le.mp a
      have p : 0 ≤ 2 * y / √(V (c - z) - V (c - z - y ^ 2)) := by positivity
      rw [abs_of_nonneg p]
      linarith [g.2]
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (sqrt_le_sqrt (by linarith)) d (abs_nonneg _) (sqrt_nonneg _)
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨y0, yc⟩ := inside z₀ t h2 h0 ht.1 ht.2
    have low := (far z₀ _ h0 h1.le y0 yc).2
    have y2 : 0 < (√(c - z₀ - us) * t) ^ 2 := by positivity
    have pos : 0 < V (c - z₀) - V (c - z₀ - (√(c - z₀ - us) * t) ^ 2) := by
      have : 0 < under V (c - z₀) ((√(c - z₀ - us) * t) ^ 2) := lt_of_lt_of_le (mul_pos s0 y2) low
      unfold under at this
      exact (div_pos_iff_of_pos_right y2).mp this
    have root : ContinuousAt (fun z : ℝ => √(c - z - us)) z₀ := by fun_prop
    exact root.mul ((continuousAt_const.mul (root.mul continuousAt_const)).div (by fun_prop) (sqrt_pos.mpr pos).ne')

/-- The angle of the whole way grows beyond all bounds, as the light turns back nearer and nearer to the top. -/
theorem Peak.way_endless {us ue : ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c) :
    Tendsto (fun z => way V us ue (c - z)) (𝓝[>] 0) atTop := by
  obtain ⟨A, hA⟩ := P.leg_any hs hs1
  obtain ⟨B, hB⟩ := P.leg_any he he1
  have r0 : 0 < 1 / √(q c) := one_div_pos.mpr (sqrt_pos.mpr P.at_edge)
  have l : Tendsto (fun z : ℝ => -(1 / √(q c) * log z)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.const_mul_atBot r0)
  refine ((hA.add hB).add_atTop (l.atTop_add_atTop l)).congr fun z => ?_
  unfold way
  ring

/-- How near to the top one has to be for all of it. -/
theorem Peak.way_continuous {us ue : ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c) :
    ∃ δ, 0 < δ ∧ δ < c - us ∧ δ < c - ue ∧ ContinuousOn (fun z => way V us ue (c - z)) (Ioc 0 δ) := by
  obtain ⟨z₁, z10, _, h⟩ := P.half_continuous
  have p : 0 < min z₁ (min (c - us) (c - ue)) := lt_min z10 (lt_min (by linarith) (by linarith))
  have a : min z₁ (min (c - us) (c - ue)) ≤ z₁ := min_le_left _ _
  have b : min z₁ (min (c - us) (c - ue)) ≤ c - us := (min_le_right _ _).trans (min_le_left _ _)
  have d : min z₁ (min (c - us) (c - ue)) ≤ c - ue := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min z₁ (min (c - us) (c - ue)) / 2, by linarith, by linarith, by linarith, fun z hz => ?_⟩
  exact ((h us z hs hz.1 (by linarith [hz.2]) (by linarith [hz.2])).add
    (h ue z he hz.1 (by linarith [hz.2]) (by linarith [hz.2]))).continuousWithinAt

/-- Light goes from one place to the other round the hole by any angle that is large enough. -/
theorem Peak.every_angle {us ue δ : ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c) (hδ : 0 < δ)
    (hc : ContinuousOn (fun z => way V us ue (c - z)) (Ioc 0 δ)) {φ : ℝ} (hφ : way V us ue (c - δ) ≤ φ) :
    ∃ z ∈ Ioc 0 δ, way V us ue (c - z) = φ :=
  gets_there hδ hc (P.way_endless hs hs1 he he1) hφ

/-- Round every round hole where light can go round: from any place outside of there to any other, after some first turns there is for every half turn
more a way of light, all of them different; they close in on the edge of the dark; and each passes it `e ^ (-π √(q c))` times as far off as the one
before, in the limit. -/
theorem Peak.rings_every (top : 0 < V c) {us ue : ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c) (ψ : ℝ) :
    ∃ n : ℕ, ∃ m : ℕ → ℝ, (∀ k, us < m k ∧ ue < m k ∧ m k < c) ∧ (∀ k : ℕ, way V us ue (m k) = ψ + π * (n + k)) ∧ Function.Injective m ∧
      Tendsto m atTop (𝓝 c) ∧
      Tendsto (fun k => (aside V (m (k + 1)) - aside V c) / (aside V (m k) - aside V c)) atTop (𝓝 (exp (-(π * √(q c))))) := by
  obtain ⟨δ, δ0, δs, δe, hc⟩ := P.way_continuous hs hs1 he he1
  obtain ⟨n, hn⟩ := exists_nat_ge ((way V us ue (c - δ) - ψ) / π)
  rw [div_le_iff₀ pi_pos] at hn
  have ex : ∀ k : ℕ, ∃ z ∈ Ioc 0 δ, way V us ue (c - z) = ψ + π * (n + k) := fun k => by
    refine P.every_angle hs hs1 he he1 δ0 hc ?_
    have : 0 ≤ π * k := by positivity
    linarith
  choose z hz e using ex
  have inf : Tendsto (fun k : ℕ => ψ + π * (n + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop pi_pos)
  have zl : Tendsto z atTop (𝓝 0) := closes_in hc hz (inf.congr fun k => (e k).symm)
  have ml : Tendsto (fun k => c - z k) atTop (𝓝 c) := by simpa using zl.const_sub c
  refine ⟨n, fun k => c - z k, fun k => ⟨by linarith [(hz k).2], by linarith [(hz k).2], by linarith [(hz k).1]⟩, e, fun j k h => ?_, ml, ?_⟩
  · have a := e j
    have b := e k
    simp only at h
    rw [h, b] at a
    have : (k : ℝ) = j := by
      have := mul_left_cancel₀ pi_pos.ne' (add_left_cancel a)
      linarith
    exact_mod_cast this.symm
  · refine P.rings_of_any top hs hs1 he he1 (ψ := ψ + π * n) (fun k => by linarith [(hz k).1]) ml fun k => ?_
    have := e k
    unfold way at this
    rw [this]
    ring

end

/-- Where light goes round a hole with a charge, 1 over how far out that is: `e` is the square of the charge, 1/4 for the most there is. -/
noncomputable def rounds_at (e : ℝ) : ℝ := 4 / (3 + √(9 - 32 * e))

theorem rounds_at_is {e : ℝ} (h1 : e ≤ 1 / 4) :
    1 ≤ √(9 - 32 * e) ∧ 0 < rounds_at e ∧ rounds_at e ≤ 1 ∧ 2 - 3 * rounds_at e + 4 * e * rounds_at e ^ 2 = 0 := by
  have r1 : 1 ≤ √(9 - 32 * e) := by
    rw [one_le_sqrt]
    linarith
  have r2 : √(9 - 32 * e) ^ 2 = 9 - 32 * e := sq_sqrt (by linarith)
  unfold rounds_at
  refine ⟨r1, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · have : 3 + √(9 - 32 * e) ≠ 0 := by positivity
    field_simp
    linear_combination 2 * r2

/-- The rings of a hole with a charge, with nothing taken for granted: there is one for every half turn more, and in the limit each is
`e ^ (π √(2 r / (3 + r)))` times thinner than the one before, with `r = √(9 - 32 e)`. That is `e ^ π` for a hole without a charge, where `r` is 3,
and `e ^ (π / √2)` for one with the most there is, where `r` is 1. -/
theorem rings_charged {e us ue : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 4) (hs : 0 < us) (hs1 : us < rounds_at e) (he : 0 < ue) (he1 : ue < rounds_at e)
    (ψ : ℝ) : ∃ n : ℕ, ∃ m : ℕ → ℝ, (∀ k, us < m k ∧ ue < m k ∧ m k < rounds_at e) ∧
      (∀ k : ℕ, way (pull e) us ue (m k) = ψ + π * (n + k)) ∧ Function.Injective m ∧ Tendsto m atTop (𝓝 (rounds_at e)) ∧
      Tendsto (fun k => (aside (pull e) (m (k + 1)) - aside (pull e) (rounds_at e)) / (aside (pull e) (m k) - aside (pull e) (rounds_at e))) atTop
        (𝓝 (exp (-(π * √(2 * √(9 - 32 * e) / (3 + √(9 - 32 * e))))))) := by
  obtain ⟨r1, c0, c1, h⟩ := rounds_at_is h1
  have top : 0 < pull e (rounds_at e) := by
    have i : pull e (rounds_at e) = rounds_at e ^ 2 * ((2 - rounds_at e) / 4) := by unfold pull; linear_combination (rounds_at e ^ 2 / 4) * h
    rw [i]
    exact mul_pos (by positivity) (by linarith)
  have := (charged_peak h0 c0 c1 h).rings_every top hs hs1 he he1 ψ
  have i : 3 * rounds_at e - 1 - 6 * e * rounds_at e ^ 2 + (1 - 4 * e * rounds_at e) * (rounds_at e - rounds_at e) -
      e * (rounds_at e - rounds_at e) ^ 2 = 2 * √(9 - 32 * e) / (3 + √(9 - 32 * e)) := by
    have a : 2 * √(9 - 32 * e) / (3 + √(9 - 32 * e)) = 2 - 3 / 2 * rounds_at e := by
      unfold rounds_at
      have : 3 + √(9 - 32 * e) ≠ 0 := by positivity
      field_simp
      ring
    rw [a]
    linear_combination (-(3 / 2)) * h
  simp only [i] at this
  exact this

/-- The more charge, the slower they thin out. -/
theorem slower {e f : ℝ} (h : e < f) (h1 : f ≤ 1 / 4) :
    √(2 * √(9 - 32 * f) / (3 + √(9 - 32 * f))) < √(2 * √(9 - 32 * e) / (3 + √(9 - 32 * e))) := by
  have a : √(9 - 32 * f) < √(9 - 32 * e) := sqrt_lt_sqrt (by linarith) (by linarith)
  have b : 0 ≤ √(9 - 32 * f) := sqrt_nonneg _
  refine sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end BlackHole
