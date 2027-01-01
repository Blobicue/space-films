import BlackHole.Every
import BlackHole.Turning

/-!
That there are rings without end round a hole that turns, for light in the plane of its gas, and that they close in on the edge of its dark.
`Turning.lean` tells how fast they thin out and takes this for granted; with this nothing is left to take for granted (`rings_turning`).
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- One half of the way changes without a jump as the place moves where the light turns back. -/
theorem Close.half_continuous {U g : ℝ → ℝ → ℝ} {T κ g₀ C l z₁ X z₀ : ℝ} (P : Close U g T κ g₀ C l z₁) (hX : X < T) (h0 : 0 < z₀) (h1 : z₀ < z₁)
    (h2 : z₀ < X) (hU : ∀ w, 0 < w → z₀ + w ≤ T → ContinuousAt (fun x : ℝ × ℝ => U x.1 x.2) (z₀, w))
    (hg : ∀ w, 0 < w → z₀ + w ≤ T → ContinuousAt (fun x : ℝ × ℝ => g x.1 x.2) (z₀, w)) :
    ContinuousAt (fun z => half U g z √(X - z)) z₀ := by
  have l0 := P.l_pos
  have C0 := P.C_nonneg
  -- With the way there counted from 0 to 1, only what is summed up moves, and not where it ends.
  have e : (fun z => half U g z √(X - z)) = fun z => ∫ t in (0 : ℝ)..1,
      √(X - z) * (2 * g z ((√(X - z) * t) ^ 2) / √(U z ((√(X - z) * t) ^ 2))) := by
    funext z
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun y => 2 * g z (y ^ 2) / √(U z (y ^ 2))) √(X - z)
    rw [mul_zero, mul_one] at this
    rw [intervalIntegral.integral_const_mul]
    exact this.symm
  rw [e]
  have near : ∀ᶠ z in 𝓝 z₀, z₀ / 2 < z ∧ z < z₁ ∧ z < X := (lt_mem_nhds (by linarith)).and ((gt_mem_nhds h1).and (gt_mem_nhds h2))
  have inside : ∀ z t, z < X → 0 < t → t ≤ 1 → 0 < (√(X - z) * t) ^ 2 ∧ z + (√(X - z) * t) ^ 2 ≤ T := by
    intro z t a t0 t1
    have r : 0 < X - z := by linarith
    have : 0 < √(X - z) := sqrt_pos.mpr r
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt r.le]
    have : (X - z) * t ^ 2 ≤ (X - z) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ t0.le t1) r.le
    linarith
  refine continuousAt_of_dominated_interval (bound := fun _ => √X * (2 * (|g₀| + C * (2 * T)) / √(l * z₀))) ?_ ?_ (by simp) ?_
  · refine Eventually.of_forall fun z => ?_
    have m : Measurable fun t : ℝ => (√(X - z) * t) ^ 2 := by fun_prop
    exact (((((P.over_along z).comp m).const_mul 2).div (((P.under_along z).measurable.comp m).sqrt)).const_mul _).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have z0 : 0 < z := by linarith [h.1]
    obtain ⟨w0, wT⟩ := inside z t h.2.2 ht.1 ht.2
    generalize (√(X - z) * t) ^ 2 = w at *
    obtain ⟨_, n2, n3⟩ := P.near z w z0 h.2.1.le w0 wT
    have low : l * z₀ ≤ U z w := (mul_le_mul_of_nonneg_left (by linarith [h.1]) l0.le).trans n2
    have high : |g z w| ≤ |g₀| + C * (2 * T) := by
      have a : |g z w| ≤ |g₀| + |g z w - g₀| := by
        have := abs_add_le g₀ (g z w - g₀)
        rwa [add_sub_cancel] at this
      have b : C * (2 * z + w) ≤ C * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) C0
      linarith
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_div, abs_of_nonneg (sqrt_nonneg (U z w)), abs_mul, abs_two]
    refine mul_le_mul (sqrt_le_sqrt (by linarith)) ?_ (by positivity) (sqrt_nonneg _)
    exact div_le_div₀ (by have := P.T_pos; positivity) (by linarith) (sqrt_pos.mpr (mul_pos l0 h0)) (sqrt_le_sqrt low)
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨w0, wT⟩ := inside z₀ t h2 ht.1 ht.2
    have pos : 0 < U z₀ ((√(X - z₀) * t) ^ 2) := lt_of_lt_of_le (by positivity) (P.near z₀ _ h0 h1.le w0 wT).2.1
    have root : ContinuousAt (fun z : ℝ => √(X - z)) z₀ := by fun_prop
    have both : ContinuousAt (fun z : ℝ => (z, (√(X - z) * t) ^ 2)) z₀ := continuousAt_id.prodMk ((root.mul continuousAt_const).pow 2)
    have a : ContinuousAt (fun z : ℝ => U z ((√(X - z) * t) ^ 2)) z₀ :=
      ContinuousAt.comp (g := fun x : ℝ × ℝ => U x.1 x.2) (f := fun z : ℝ => (z, (√(X - z) * t) ^ 2)) (hU _ w0 wT) both
    have b : ContinuousAt (fun z : ℝ => g z ((√(X - z) * t) ^ 2)) z₀ :=
      ContinuousAt.comp (g := fun x : ℝ × ℝ => g x.1 x.2) (f := fun z : ℝ => (z, (√(X - z) * t) ^ 2)) (hg _ w0 wT) both
    exact root.mul ((continuousAt_const.mul b).div a.sqrt (sqrt_pos.mpr pos).ne')

section
variable {p : ℝ} (h1 : 1 < p) (h2 : p < 2)
include h1 h2

/-- Outside of where light goes round, what it is divided by is never 0. -/
theorem never_zero {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ p ^ 2 / 2) : 0 < 1 - u + turning p ^ 2 * u ^ 2 := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  have q1 : 1 < p ^ 2 := by nlinarith
  obtain ⟨t1, _, _, _⟩ := at_top h1 h2
  have a1 : 2 * turning p ^ 2 * (p ^ 2 / 2) ≤ 1 := by
    have : 2 * turning p ^ 2 * (p ^ 2 / 2) = (3 * p ^ 2 - 4) ^ 2 / (4 * p ^ 4) := by unfold turning; field_simp; ring
    rw [this, div_le_one (by positivity)]
    nlinarith
  have d0 : 0 < ((4 - p ^ 2) / (4 * p)) ^ 2 := by positivity
  have := (over_shape (c := p ^ 2 / 2) (S := 1) (a := turning p) (z := 0) (w := p ^ 2 / 2 - u) (e := 0) (M := 1) (by positivity) one_pos one_pos d0 t1 a1
    le_rfl (by linarith) (by linarith) le_rfl (by norm_num)).1
  rwa [show p ^ 2 / 2 - 0 - (p ^ 2 / 2 - u) = u by ring] at this

/-- How far aside light passes changes without a jump, near the top. -/
theorem passing_near : ∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt (fun z : ℝ => passing (turning p) (p ^ 2 / 2 - z)) z := by
  have p0 : 0 < p := by linarith
  obtain ⟨_, _, t3, _⟩ := at_top h1 h2
  have cr : Continuous (fun z : ℝ => (p ^ 2 / 2 - z) * (turning p * (p ^ 2 / 2 - z) + √(1 - (p ^ 2 / 2 - z) + turning p ^ 2 * (p ^ 2 / 2 - z) ^ 2))) := by
    fun_prop
  have pos : 0 < (p ^ 2 / 2 - 0) * (turning p * (p ^ 2 / 2 - 0) + √(1 - (p ^ 2 / 2 - 0) + turning p ^ 2 * (p ^ 2 / 2 - 0) ^ 2)) := by
    simp only [sub_zero]
    rw [t3]
    positivity
  filter_upwards [cr.continuousAt.eventually (lt_mem_nhds pos)] with z hz
  unfold passing
  exact continuousAt_const.add (continuousAt_const.div cr.continuousAt hz.ne')

/-- The angle of the whole way changes without a jump, near enough to the top. -/
theorem turning_continuous {us ue : ℝ} (hs : 0 < us) (hs1 : us < p ^ 2 / 2) (he : 0 < ue) (he1 : ue < p ^ 2 / 2) :
    ∃ δ, 0 < δ ∧ δ < p ^ 2 / 2 - us ∧ δ < p ^ 2 / 2 - ue ∧
      ContinuousOn (fun z => round_leg (turning p) us (p ^ 2 / 2 - z) + round_leg (turning p) ue (p ^ 2 / 2 - z)) (Ioc 0 δ) := by
  obtain ⟨C, l, z₁, P, eq⟩ := turning_close h1 h2
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp (passing_near h1 h2)
  have one : ∀ v z₀, 0 < v → 0 < z₀ → z₀ < z₁ → z₀ < ε → z₀ < p ^ 2 / 2 - v →
      ContinuousAt (fun z => round_leg (turning p) v (p ^ 2 / 2 - z)) z₀ := by
    intro v z₀ v0 a0 a1 a2 a3
    have cA := hε (y := z₀) (by rw [dist_zero_right, norm_eq_abs, abs_of_pos a0]; exact a2)
    have h := P.half_continuous (X := p ^ 2 / 2 - v) (by linarith) a0 a1 a3 (fun w _ _ => ?_) fun w w0 wT => ?_
    · refine h.congr ?_
      filter_upwards [lt_mem_nhds a0, gt_mem_nhds a1] with z b0 b1
      exact leg_is (eq z b0 b1.le)
    · have cB : ContinuousAt (fun x : ℝ × ℝ => passing (turning p) (p ^ 2 / 2 - x.1)) (z₀, w) :=
        ContinuousAt.comp (g := fun z : ℝ => passing (turning p) (p ^ 2 / 2 - z)) (f := Prod.fst) cA continuousAt_fst
      unfold under_turning
      fun_prop
    · have cB : ContinuousAt (fun x : ℝ × ℝ => passing (turning p) (p ^ 2 / 2 - x.1)) (z₀, w) :=
        ContinuousAt.comp (g := fun z : ℝ => passing (turning p) (p ^ 2 / 2 - z)) (f := Prod.fst) cA continuousAt_fst
      have n1 : ContinuousAt (fun x : ℝ × ℝ => passing (turning p) (p ^ 2 / 2 - x.1) -
          (passing (turning p) (p ^ 2 / 2 - x.1) - turning p) * (p ^ 2 / 2 - x.1 - x.2)) (z₀, w) := by fun_prop
      have n2 : ContinuousAt (fun x : ℝ × ℝ => 1 - (p ^ 2 / 2 - x.1 - x.2) + turning p ^ 2 * (p ^ 2 / 2 - x.1 - x.2) ^ 2) (z₀, w) := by fun_prop
      have n3 := never_zero h1 h2 (u := p ^ 2 / 2 - z₀ - w) (by linarith) (by linarith)
      unfold over_turning goes_round
      exact n1.div n2 n3.ne'
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ, 0 < δ ∧ δ < min (min z₁ ε) (min (p ^ 2 / 2 - us) (p ^ 2 / 2 - ue)) :=
    exists_between (lt_min (lt_min P.z_pos ε0) (lt_min (by linarith) (by linarith)))
  obtain ⟨d1, d2⟩ := lt_min_iff.mp hδ
  obtain ⟨d3, d4⟩ := lt_min_iff.mp d1
  obtain ⟨d5, d6⟩ := lt_min_iff.mp d2
  refine ⟨δ, δ0, d5, d6, fun z hz => ?_⟩
  exact ((one us z hs hz.1 (hz.2.trans_lt d3) (hz.2.trans_lt d4) (hz.2.trans_lt d5)).add
    (one ue z he hz.1 (hz.2.trans_lt d3) (hz.2.trans_lt d4) (hz.2.trans_lt d6))).continuousWithinAt

/-- It grows beyond all bounds, as the light turns back nearer and nearer to the top. -/
theorem turning_endless {us ue : ℝ} (hs : 0 < us) (hs1 : us < p ^ 2 / 2) (he : 0 < ue) (he1 : ue < p ^ 2 / 2) :
    Tendsto (fun z => round_leg (turning p) us (p ^ 2 / 2 - z) + round_leg (turning p) ue (p ^ 2 / 2 - z)) (𝓝[>] 0) atTop := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  have r3 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  obtain ⟨A, hA⟩ := turning_leg h1 h2 hs hs1
  obtain ⟨B, hB⟩ := turning_leg h1 h2 he he1
  have r0 : 0 < 1 / (√3 * (4 - p ^ 2) / (4 * p)) := by positivity
  generalize 1 / (√3 * (4 - p ^ 2) / (4 * p)) = r at *
  have l : Tendsto (fun z : ℝ => -(r * log z)) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.const_mul_atBot r0)
  refine ((hA.add hB).add_atTop (l.atTop_add_atTop l)).congr fun z => ?_
  ring

/-- The rings of a hole that turns, in the plane of its gas, with nothing taken for granted. From any place outside of where light goes round to any other,
after some first turns there is for every angle `θ` more a way of light, all of them different; they close in on the edge of the dark; and each passes it
`e ^ (-θ √3 (4 - p²) / (4 p))` times as far off as the one before, in the limit. With `θ` as a whole turn, `2 π`, these are the rings that one and the same
thing is seen in on one side of the hole. -/
theorem rings_turning {us ue θ : ℝ} (hs : 0 < us) (hs1 : us < p ^ 2 / 2) (he : 0 < ue) (he1 : ue < p ^ 2 / 2) (hθ : 0 < θ) (ψ : ℝ) :
    ∃ n : ℕ, ∃ m : ℕ → ℝ, (∀ k, us < m k ∧ ue < m k ∧ m k < p ^ 2 / 2) ∧
      (∀ k : ℕ, round_leg (turning p) us (m k) + round_leg (turning p) ue (m k) = ψ + θ * (n + k)) ∧ Function.Injective m ∧
      Tendsto m atTop (𝓝 (p ^ 2 / 2)) ∧
      Tendsto (fun k => (passing (turning p) (m (k + 1)) - passing (turning p) (p ^ 2 / 2)) / (passing (turning p) (m k) - passing (turning p) (p ^ 2 / 2)))
        atTop (𝓝 (exp (-(θ * (√3 * (4 - p ^ 2) / (4 * p)))))) := by
  obtain ⟨δ, δ0, δs, δe, hc⟩ := turning_continuous h1 h2 hs hs1 he he1
  obtain ⟨n, hn⟩ := exists_nat_ge ((round_leg (turning p) us (p ^ 2 / 2 - δ) + round_leg (turning p) ue (p ^ 2 / 2 - δ) - ψ) / θ)
  rw [div_le_iff₀ hθ] at hn
  have ex : ∀ k : ℕ, ∃ z ∈ Ioc 0 δ, round_leg (turning p) us (p ^ 2 / 2 - z) + round_leg (turning p) ue (p ^ 2 / 2 - z) = ψ + θ * (n + k) := fun k => by
    refine gets_there δ0 hc (turning_endless h1 h2 hs hs1 he he1) ?_
    have : 0 ≤ θ * k := by positivity
    linarith
  choose z hz e using ex
  have inf : Tendsto (fun k : ℕ => ψ + θ * (n + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hθ)
  have zl : Tendsto z atTop (𝓝 0) := closes_in hc hz (inf.congr fun k => (e k).symm)
  have ml : Tendsto (fun k => p ^ 2 / 2 - z k) atTop (𝓝 (p ^ 2 / 2)) := by simpa using zl.const_sub (p ^ 2 / 2)
  have lt : ∀ k, p ^ 2 / 2 - z k < p ^ 2 / 2 := fun k => by linarith [(hz k).1]
  have h4 : ∀ k : ℕ, round_leg (turning p) us (p ^ 2 / 2 - z k) + round_leg (turning p) ue (p ^ 2 / 2 - z k) = ψ + θ * n + θ * k := fun k => by
    rw [e k]
    ring
  refine ⟨n, fun k => p ^ 2 / 2 - z k, fun k => ⟨by linarith [(hz k).2], by linarith [(hz k).2], by linarith [(hz k).1]⟩, e, fun j k h => ?_, ml, ?_⟩
  · have a := e j
    have b := e k
    simp only at h
    rw [h, b] at a
    have : (k : ℝ) = j := by
      have := mul_left_cancel₀ hθ.ne' (add_left_cancel a)
      linarith
    exact_mod_cast this.symm
  · exact turning_rings h1 h2 (m := fun k => p ^ 2 / 2 - z k) hs hs1 he he1 lt ml h4

end

end BlackHole
