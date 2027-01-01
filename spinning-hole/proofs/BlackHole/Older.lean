import BlackHole.Ring

/-!
How much older each picture of the same thing is than the one before. Light that goes half a turn more round the hole is longer on its way,
and in the end always by the same: `π` times half the root of 27, which is 8.16 times what light needs for one radius of the horizon. So the
rings at the edge of the dark show one and the same thing at one moment of its past after the other: `older`.

That too is known (Gralla and Lupsasca 2020, also for holes that turn), and proved here as a limit from the exact time.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- How much time passes far away for each bit of angle, where `u` is 1 over how far out light is that comes no nearer than to `m`:
`1 / (b u² (1 - u))`, with `b` as far as it would pass. -/
noncomputable def lasts (m u : ℝ) : ℝ := √(bend m) / (u ^ 2 * (1 - u))

/-- Where light goes round and round, that is `passes (2 / 3)`, half the root of 27. -/
theorem lasts_edge : lasts (2 / 3) (2 / 3) = passes (2 / 3) := by
  have e : bend (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ 2 * (1 - 2 / 3) := by unfold bend; ring
  have p : 0 < bend (2 / 3 : ℝ) := by unfold bend; norm_num
  unfold lasts passes
  rw [← e, div_eq_div_iff p.ne' (sqrt_pos.mpr p).ne', one_mul, mul_self_sqrt p.le]

/-- The time from where the way is nearest to the hole. -/
noncomputable def spent (m y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, lasts m (m - s ^ 2) * pays m s

/-- How long light needs from `us` in to `m` and out again to `ue`. -/
noncomputable def travels (us ue m : ℝ) : ℝ := spent m √(m - us) + spent m √(m - ue)

section one
variable {us : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3)
include hs hs1

/-- What there is of time besides the angle is never much, however near the light comes. -/
theorem besides_small {z y : ℝ} (hz : 0 < z) (hz1 : z ≤ 1 / 18) (hz2 : z ≤ us / 2) (hy : y ^ 2 ≤ 2 / 3 - us) :
    ‖(lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) - passes (2 / 3)) * pays (2 / 3 - z) y‖ ≤ 72 * passes (2 / 3) / us ^ 2 := by
  have hG : 0 < 2 * z + y ^ 2 := by positivity
  have hS := slope_big hz hz1 (sq_nonneg y) (by linarith)
  have q0 := sqrt_pos.mpr hG
  have q2 := sq_sqrt hG.le
  have low : √(2 * z + y ^ 2) / 3 ≤ √(slope (2 / 3 - z) (y ^ 2)) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, q2]
    linarith
  rw [pays_near (by linarith)]
  set w := z + y ^ 2 with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 2 / 3 - us / 2 := by linarith
  have uw : 2 / 3 - z - y ^ 2 = 2 / 3 - w := by rw [hw]; ring
  rw [uw]
  have wq : w ^ 2 ≤ √(2 * z + y ^ 2) := by
    have a : w ≤ √(2 * z + y ^ 2) ^ 2 := by rw [q2, hw]; linarith
    have b : √(2 * z + y ^ 2) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have c : w ≤ √(2 * z + y ^ 2) := a.trans (by nlinarith)
    nlinarith
  generalize √(2 * z + y ^ 2) = q at q0 low wq
  generalize √(slope (2 / 3 - z) (y ^ 2)) = p at low ⊢
  have p0 : 0 < p := by linarith
  -- The edge, and what is there.
  have eB : bend (2 / 3 : ℝ) = 4 / 27 := by unfold bend; norm_num
  have B0 : 0 < bend (2 / 3 : ℝ) := by rw [eB]; norm_num
  have r0 := sqrt_pos.mpr B0
  have r2 := sq_sqrt B0.le
  have Bz : bend (2 / 3 - z) = bend (2 / 3) - z ^ 2 * (1 - z) := bend_near z
  have Bz0 : 0 ≤ bend (2 / 3 - z) := by
    rw [Bz, eB]; nlinarith [sq_nonneg z]
  have t0 := sqrt_nonneg (bend (2 / 3 - z))
  have t2 := sq_sqrt Bz0
  have rt : √(bend (2 / 3 - z)) ≤ √(bend (2 / 3)) := by
    refine sqrt_le_sqrt ?_
    rw [Bz]
    have : 0 ≤ z ^ 2 * (1 - z) := mul_nonneg (sq_nonneg z) (by linarith)
    linarith
  unfold lasts passes
  generalize √(bend (2 / 3 - z)) = t at t0 t2 rt ⊢
  generalize √(bend (2 / 3)) = r at r0 r2 rt ⊢
  have u0 : us / 2 ≤ 2 / 3 - w := by linarith
  have cube : us ^ 2 / 12 ≤ (2 / 3 - w) ^ 2 * (1 - (2 / 3 - w)) := by
    have a : (us / 2) ^ 2 ≤ (2 / 3 - w) ^ 2 := pow_le_pow_left₀ (by linarith) u0 2
    have b : 1 / 3 ≤ 1 - (2 / 3 - w) := by linarith
    nlinarith [mul_le_mul a b (by norm_num) (sq_nonneg _)]
  have g0 : 0 < (2 / 3 - w) ^ 2 * (1 - (2 / 3 - w)) := lt_of_lt_of_le (by positivity) cube
  have ge : (2 / 3 - w) ^ 2 * (1 - (2 / 3 - w)) = r ^ 2 - w ^ 2 * (1 - w) := by rw [r2, eB]; ring
  generalize (2 / 3 - w) ^ 2 * (1 - (2 / 3 - w)) = D at cube g0 ge ⊢
  have ww : 0 ≤ w ^ 2 * (1 - w) := mul_nonneg (sq_nonneg w) (by linarith)
  have ww1 : w ^ 2 * (1 - w) ≤ w ^ 2 := by nlinarith [mul_nonneg (sq_nonneg w) w0.le]
  have zw : z ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hz.le (by rw [hw]; linarith [sq_nonneg y]) 2
  have num : |t * r - D| ≤ w ^ 2 := by
    have a : t * r ≤ r ^ 2 := by nlinarith
    have b : r ^ 2 - t * r ≤ z ^ 2 := by
      have c : (r - t) * (r + t) = z ^ 2 * (1 - z) := by
        have : (r - t) * (r + t) = r ^ 2 - t ^ 2 := by ring
        rw [this, r2, t2, Bz]; ring
      have d : z ^ 2 * (1 - z) ≤ z ^ 2 := by nlinarith [mul_nonneg (sq_nonneg z) hz.le]
      nlinarith [mul_nonneg (sub_nonneg.mpr rt) t0]
    rw [abs_le]
    constructor <;> linarith
  have e : t / D - 1 / r = (t * r - D) / (D * r) := by field_simp
  have Dr := mul_pos g0 r0
  have one : |t * r - D| / (D * r) ≤ q / (us ^ 2 / 12 * r) := by
    refine div_le_div₀ q0.le (num.trans wq) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right cube r0.le
  have two : 2 / p ≤ 6 / q := by
    rw [div_le_div_iff₀ p0 q0]; linarith
  rw [e, norm_mul, norm_eq_abs, norm_eq_abs, abs_div, abs_of_pos Dr, abs_of_pos (div_pos two_pos p0)]
  calc |t * r - D| / (D * r) * (2 / p) ≤ q / (us ^ 2 / 12 * r) * (6 / q) :=
        mul_le_mul one two (div_pos two_pos p0).le (by positivity)
    _ = 72 * (1 / r) / us ^ 2 := by field_simp; ring

omit hs hs1 in
theorem lasts_moves {m u : ℝ → ℝ} {x : ℝ} (hm : ContinuousAt m x) (hu : ContinuousAt u x) (h0 : 0 < u x) (h1 : u x < 1) :
    ContinuousAt (fun t => lasts (m t) (u t)) x := by
  have a : ContinuousAt (fun t => √(bend (m t))) x := by
    have a0 : ContinuousAt (fun t => √(m t ^ 2 * (1 - m t))) x := ((hm.pow 2).mul (continuousAt_const.sub hm)).sqrt
    refine a0.congr (Eventually.of_forall fun t => ?_)
    have e : bend (m t) = m t ^ 2 * (1 - m t) := by unfold bend; ring
    change √(m t ^ 2 * (1 - m t)) = √(bend (m t))
    rw [e]
  have b : ContinuousAt (fun t => u t ^ 2 * (1 - u t)) x := (hu.pow 2).mul (continuousAt_const.sub hu)
  exact a.div b (mul_pos (pow_pos h0 2) (sub_pos.mpr h1)).ne'

omit hs in
theorem time_goes_on {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1 / 18) (hz2 : z ≤ us / 2) :
    ContinuousOn (fun y => lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) * pays (2 / 3 - z) y) (Icc 0 √(2 / 3 - us)) := by
  refine ContinuousOn.mul (fun y hy => ?_) (pays_continuous (by linarith) (by linarith)).continuousOn
  have a : y ^ 2 ≤ √(2 / 3 - us) ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
  rw [sq_sqrt (by linarith)] at a
  have e : ContinuousAt (fun y : ℝ => 2 / 3 - z - y ^ 2) y := continuousAt_const.sub (continuousAt_id.pow 2)
  exact (lasts_moves (m := fun _ => 2 / 3 - z) continuousAt_const e (by linarith) (by linarith [sq_nonneg y])).continuousWithinAt

/-- One leg of the way: its time grows as its angle, `passes (2 / 3)` for each of it. -/
theorem leg_time : ∃ c, Tendsto (fun z => spent (2 / 3 - z) √(2 / 3 - z - us) - passes (2 / 3) * swept (2 / 3 - z) √(2 / 3 - z - us))
    (𝓝[>] 0) (𝓝 c) := by
  set Y := √(2 / 3 - us) with hY
  have Y0 : 0 < Y := sqrt_pos.mpr (by linarith)
  have Y2 : Y ^ 2 = 2 / 3 - us := sq_sqrt (by linarith)
  let F : ℝ → ℝ → ℝ := fun z y => (lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) - passes (2 / 3)) * pays (2 / 3 - z) y
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ 1 / 18 ∧ z ≤ us / 2 := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min (1 / 18) (us / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, b.2.le⟩
  have whole : Tendsto (fun z => ∫ y in (0 : ℝ)..Y, F z y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..Y, F 0 y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 72 * passes (2 / 3) / us ^ 2) ?_ ?_ (by simp) ?_
    · filter_upwards [near] with z h
      have a : Measurable fun y : ℝ => lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) := by unfold lasts; fun_prop
      have b : Measurable (pays (2 / 3 - z)) := (pays_continuous (by linarith [h.2.1]) (by linarith [h.1])).measurable
      exact ((a.sub_const _).mul b).aestronglyMeasurable
    · filter_upwards [near] with z h
      refine Eventually.of_forall fun y hy => ?_
      rw [uIoc_of_le Y0.le] at hy
      exact besides_small hs hs1 h.1 h.2.1 h.2.2 (by rw [← Y2]; exact pow_le_pow_left₀ hy.1.le hy.2 2)
    · refine Eventually.of_forall fun y hy => ?_
      rw [uIoc_of_le Y0.le] at hy
      have h1 : y ^ 2 ≤ 2 / 3 - us := by rw [← Y2]; exact pow_le_pow_left₀ hy.1.le hy.2 2
      have h2 : 0 < y ^ 2 := by have := hy.1; positivity
      have h3 : 0 < slope (2 / 3 - 0) (min (y ^ 2) (2 / 3 - 0)) := by
        rw [sub_zero, min_eq_left (by linarith)]
        have : slope (2 / 3) (y ^ 2) = y ^ 2 * (1 - y ^ 2) := by unfold slope; ring
        rw [this]
        exact mul_pos h2 (by linarith)
      have c1 : ContinuousAt (fun z : ℝ => pays (2 / 3 - z) y) 0 := by
        unfold pays
        refine continuousAt_const.div ?_ (sqrt_pos.mpr h3).ne'
        unfold slope
        fun_prop
      have c2 : ContinuousAt (fun z : ℝ => lasts (2 / 3 - z) (2 / 3 - z - y ^ 2)) 0 := by
        have e1 : ContinuousAt (fun z : ℝ => 2 / 3 - z) 0 := continuousAt_const.sub continuousAt_id
        exact lasts_moves e1 (e1.sub continuousAt_const) (by linarith) (by linarith)
      have t : ContinuousAt (fun z => F z y) 0 := (c2.sub continuousAt_const).mul c1
      exact t.tendsto.mono_left nhdsWithin_le_nhds
  have toY : Tendsto (fun z : ℝ => √(2 / 3 - z - us)) (𝓝[>] 0) (𝓝 Y) := by
    have : ContinuousAt (fun z : ℝ => √(2 / 3 - z - us)) 0 := by fun_prop
    simpa [hY] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have rest : Tendsto (fun z => ∫ y in Y..√(2 / 3 - z - us), F z y) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun z : ℝ => 72 * passes (2 / 3) / us ^ 2 * |√(2 / 3 - z - us) - Y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((toY.sub_const Y).abs).const_mul (72 * passes (2 / 3) / us ^ 2)
    refine squeeze_zero_norm' ?_ b
    filter_upwards [near] with z h
    have le : √(2 / 3 - z - us) ≤ Y := sqrt_le_sqrt (by linarith [h.1])
    refine norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_comm, uIoc_of_le le] at hy
    have y0 : 0 ≤ y := (sqrt_nonneg _).trans hy.1.le
    exact besides_small hs hs1 h.1 h.2.1 h.2.2 (by rw [← Y2]; exact pow_le_pow_left₀ y0 hy.2 2)
  refine ⟨_, (whole.add rest).congr' ?_⟩
  filter_upwards [near] with z h
  have le : √(2 / 3 - z - us) ≤ Y := sqrt_le_sqrt (by linarith [h.1])
  have on := time_goes_on hs1 h.1 h.2.1 h.2.2
  have ints : ∀ a ∈ Icc 0 Y, ∀ b ∈ Icc 0 Y,
      IntervalIntegrable (fun y => lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) * pays (2 / 3 - z) y) volume a b := fun a ha b hb =>
    (on.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have pint : ∀ a b, IntervalIntegrable (fun y => passes (2 / 3) * pays (2 / 3 - z) y) volume a b := fun a b =>
    ((pays_continuous (by linarith [h.2.1]) (by linarith [h.1])).const_mul _).intervalIntegrable a b
  have in0 : (0 : ℝ) ∈ Icc 0 Y := ⟨le_rfl, Y0.le⟩
  have inY : Y ∈ Icc 0 Y := ⟨Y0.le, le_rfl⟩
  have inz : √(2 / 3 - z - us) ∈ Icc 0 Y := ⟨sqrt_nonneg _, le⟩
  have eF : F z = fun y => lasts (2 / 3 - z) (2 / 3 - z - y ^ 2) * pays (2 / 3 - z) y - passes (2 / 3) * pays (2 / 3 - z) y := by
    funext y; simp only [F]; ring
  rw [eF, integral_add_adjacent_intervals ((ints _ in0 _ inY).sub (pint _ _)) ((ints _ inY _ inz).sub (pint _ _)),
    integral_sub (ints _ in0 _ inz) (pint _ _), intervalIntegral.integral_const_mul]
  rfl
end one

/-- Each picture of the same thing shows it `π` times half the root of 27 earlier than the one before, the more exactly the nearer they are to
the edge of the dark: 8.16 times what light needs for one radius. The pictures are those of `ring_law`. -/
theorem older {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he : 0 < ue) (he1 : ue < 2 / 3)
    (h1 : ∀ k, us < m k) (h2 : ∀ k, ue < m k) (h3 : ∀ k, m k < 2 / 3) (h4 : ∀ k : ℕ, around us ue (m k) = ψ + π * k) :
    Tendsto (fun k => travels us ue (m (k + 1)) - travels us ue (m k)) atTop (𝓝 (π * passes (2 / 3))) := by
  obtain ⟨a, ha⟩ := leg_time hs hs1
  obtain ⟨b, hb⟩ := leg_time he he1
  have near := comes_near hs h1 h2 h3 h4
  have L := (ha.add hb).comp near
  have := ((L.comp (tendsto_add_atTop_nat 1)).sub L).add_const (π * passes (2 / 3))
  rw [sub_self, zero_add] at this
  refine this.congr fun k => ?_
  have e : ∀ k, 2 / 3 - (2 / 3 - m k) = m k := fun k => by ring
  have g := h4 k
  have g1 := h4 (k + 1)
  push_cast at g1
  unfold around at g g1
  simp only [Function.comp_apply, e]
  unfold travels
  linear_combination passes (2 / 3) * g - passes (2 / 3) * g1

theorem edge_is : passes (2 / 3) = 3 * √3 / 2 := by
  have h : bend (2 / 3 : ℝ) = (2 / (3 * √3)) ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num)]
    unfold bend
    norm_num
  unfold passes
  rw [h, sqrt_sq (by positivity), one_div_div]

end BlackHole
