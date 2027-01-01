import BlackHole.Older

/-!
Where the rings are. `ring_law` says how much nearer to the edge of the dark each next one is; here is the number that it leaves open, for
light that comes from far away and goes far away again: its angle and how near to the edge it passes, as a part of the edge, are tied by
`216 (7 - 4 √3)`, which is 15.5: `darwin`. So the `n`th ring begins `15.5 e ^ (- n π)` of the edge outside of it.

The number is that of Charles Darwin (1959), a grandson of the other one. He found it with elliptic integrals; here it comes from two that
can be summed up, as `leg` does for each place that light comes from or goes to, however far out.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

theorem slope_edge (w : ℝ) : slope (2 / 3) w = w * (1 - w) := by unfold slope; ring

theorem pays_edge {y : ℝ} (hy : 0 ≤ y) (hy1 : y ^ 2 ≤ 2 / 3) : pays (2 / 3) y = 2 / (y * √(1 - y ^ 2)) := by
  rw [pays, min_eq_left hy1, slope_edge, sqrt_mul (sq_nonneg y), sqrt_sq hy]

theorem apart {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (h : s ^ 2 = 1 - y ^ 2) : 2 / (y * s) - 2 / y = 2 * y / (s * (1 + s)) := by
  have a : y * s ≠ 0 := (mul_pos hy hs).ne'
  have b : s * (1 + s) ≠ 0 := (mul_pos hs (by linarith)).ne'
  rw [div_sub_div _ _ a hy.ne', div_eq_div_iff (mul_ne_zero a hy.ne') b]
  linear_combination (-2 * y * s) * h

theorem half_sum {y : ℝ} (hy1 : y ^ 2 ≤ 2 / 3) :
    HasDerivAt (fun y : ℝ => -2 * log (1 + √(1 - y ^ 2))) (2 * y / (√(1 - y ^ 2) * (1 + √(1 - y ^ 2)))) y := by
  have p : 0 < 1 - y ^ 2 := by linarith
  have q := sqrt_pos.mpr p
  have a : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_sub 1
  have b : HasDerivAt (fun y : ℝ => 1 + √(1 - y ^ 2)) (-(2 * y) / (2 * √(1 - y ^ 2))) y := (a.sqrt p.ne').const_add 1
  refine ((b.log (by positivity)).const_mul (-2)).congr_deriv ?_
  field_simp

theorem half_continuous {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ^ 2 ≤ 2 / 3) (hb1 : b ^ 2 ≤ 2 / 3) :
    ∀ y ∈ uIcc a b, 0 ≤ y ∧ y ^ 2 ≤ 2 / 3 := fun y hy => by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hy
    exact ⟨ha.trans hy.1, (pow_le_pow_left₀ (ha.trans hy.1) hy.2 2).trans hb1⟩
  · rw [uIcc_of_ge h] at hy
    exact ⟨hb.trans hy.1, (pow_le_pow_left₀ (hb.trans hy.1) hy.2 2).trans ha1⟩

/-- What is between the two angles in the end, near the middle of the way. -/
theorem gap_sum {a : ℝ} (ha : 0 ≤ a) (ha1 : a ^ 2 ≤ 2 / 3) :
    ∫ y in (0 : ℝ)..a, (pays (2 / 3) y - 2 / √(y ^ 2)) = 2 * log 2 - 2 * log (1 + √(1 - a ^ 2)) := by
  have within := half_continuous le_rfl ha (by norm_num) ha1
  have e : ∀ y ∈ uIcc 0 a, pays (2 / 3) y - 2 / √(y ^ 2) = 2 * y / (√(1 - y ^ 2) * (1 + √(1 - y ^ 2))) := fun y hy => by
    obtain ⟨y0, y1⟩ := within y hy
    rw [pays_edge y0 y1, sqrt_sq y0]
    have p : 0 < 1 - y ^ 2 := by linarith
    have q := sqrt_pos.mpr p
    have q2 := sq_sqrt p.le
    rcases y0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact apart h q q2
  have c : ContinuousOn (fun y : ℝ => 2 * y / (√(1 - y ^ 2) * (1 + √(1 - y ^ 2)))) (uIcc 0 a) := by
    have r : Continuous fun y : ℝ => √(1 - y ^ 2) := (continuous_const.sub (continuous_id.pow 2)).sqrt
    have n : Continuous fun y : ℝ => 2 * y := continuous_const.mul continuous_id
    have d : Continuous fun y : ℝ => √(1 - y ^ 2) * (1 + √(1 - y ^ 2)) := r.mul (continuous_const.add r)
    refine n.continuousOn.div d.continuousOn fun y hy => ?_
    have p : 0 < √(1 - y ^ 2) := sqrt_pos.mpr (by linarith [(within y hy).2])
    exact (mul_pos p (by linarith)).ne'
  rw [integral_congr e, integral_eq_sub_of_hasDerivAt (fun y hy => half_sum (within y hy).2) c.intervalIntegrable]
  have : (1 : ℝ) + √(1 - 0 ^ 2) = 2 := by norm_num
  rw [this]
  ring

/-- And the angle itself, further out. -/
theorem far_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ^ 2 ≤ 2 / 3) (hb1 : b ^ 2 ≤ 2 / 3) :
    ∫ y in a..b, pays (2 / 3) y = (2 * log b - 2 * log (1 + √(1 - b ^ 2))) - (2 * log a - 2 * log (1 + √(1 - a ^ 2))) := by
  have within := half_continuous ha.le hb.le ha1 hb1
  have pos : ∀ y ∈ uIcc a b, 0 < y := fun y hy => (lt_min ha hb).trans_le hy.1
  have d : ∀ y ∈ uIcc a b, HasDerivAt (fun y : ℝ => 2 * log y + -2 * log (1 + √(1 - y ^ 2))) (pays (2 / 3) y) y := fun y hy => by
    obtain ⟨y0, y1⟩ := within y hy
    have h := pos y hy
    have p : 0 < 1 - y ^ 2 := by linarith
    have q := sqrt_pos.mpr p
    have q2 := sq_sqrt p.le
    refine (((hasDerivAt_log h.ne').const_mul 2).add (half_sum y1)).congr_deriv ?_
    rw [pays_edge y0 y1]
    rw [← div_eq_mul_inv]
    linarith [apart h q q2]
  have c : ContinuousOn (fun y : ℝ => 2 / (y * √(1 - y ^ 2))) (uIcc a b) := by
    have r : Continuous fun y : ℝ => √(1 - y ^ 2) := (continuous_const.sub (continuous_id.pow 2)).sqrt
    have d : Continuous fun y : ℝ => y * √(1 - y ^ 2) := continuous_id.mul r
    refine continuousOn_const.div d.continuousOn fun y hy => ?_
    have : 0 < 1 - y ^ 2 := by linarith [(within y hy).2]
    exact (mul_pos (pos y hy) (sqrt_pos.mpr this)).ne'
  have c' : ContinuousOn (pays (2 / 3)) (uIcc a b) := c.congr fun y hy => pays_edge (within y hy).1 (within y hy).2
  rw [integral_eq_sub_of_hasDerivAt d c'.intervalIntegrable]
  ring

/-- One leg of the way, from as far out as `us` says, 0 for light from far away: how much more it is than the logarithm. -/
theorem leg {us : ℝ} (hs : 0 ≤ us) (hs1 : us < 2 / 3) :
    Tendsto (fun z => swept (2 / 3 - z) √(2 / 3 - z - us) + log z) (𝓝[>] 0)
      (𝓝 (3 * log 2 + log (2 / 3 - us) - 2 * log (1 + √(1 / 3 + us)))) := by
  set Y := √(2 / 3 - us) with hY
  have Y0 : 0 < Y := sqrt_pos.mpr (by linarith)
  have Y2 : Y ^ 2 = 2 / 3 - us := sq_sqrt (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = Y / 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; linarith
  have a2 : a ^ 2 ≤ 1 / 6 := by rw [ha, div_pow, Y2]; linarith
  have aY : a < Y := by rw [ha]; linarith
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ 1 / 18 := by
    have h : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < 1 / 18 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [h, self_mem_nhdsWithin] with z h h0
    exact ⟨h0, h.le⟩
  have ints : ∀ z, 0 < z → z ≤ 1 / 18 → ∀ a b, IntervalIntegrable (pays (2 / 3 - z)) volume a b := fun z h h1 a b =>
    (pays_continuous (by linarith) (by linarith)).intervalIntegrable a b
  -- Near the middle of the way, beside the angle that can be summed up.
  have inner : Tendsto (fun z => swept (2 / 3 - z) a + log z) (𝓝[>] 0)
      (𝓝 (2 * log 2 - 2 * log (1 + √(1 - a ^ 2)) + (2 * log (2 * a) - log 2))) := by
    have hc := gap_limit a0.le (by linarith)
    rw [gap_sum a0.le (by linarith)] at hc
    have l : Tendsto (fun z : ℝ => 2 * log (a + √(2 * z + a ^ 2)) - log 2) (𝓝[>] 0) (𝓝 (2 * log (2 * a) - log 2)) := by
      have : ContinuousAt (fun z : ℝ => 2 * log (a + √(2 * z + a ^ 2)) - log 2) 0 := by
        have h : a + √(2 * 0 + a ^ 2) ≠ 0 := by positivity
        fun_prop (disch := assumption)
      have e : 2 * log (a + √(2 * 0 + a ^ 2)) - log 2 = 2 * log (2 * a) - log 2 := by
        rw [mul_zero, zero_add, sqrt_sq a0.le, two_mul a]
      rw [← e]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine (hc.add l).congr' ?_
    filter_upwards [near] with z h
    have hz := h.1
    have c2 : Continuous fun y : ℝ => 2 / √(2 * z + y ^ 2) :=
      continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (by positivity)).ne'
    rw [integral_sub (ints z h.1 h.2 _ _) (c2.intervalIntegrable _ _), plain_sum hz, log_mul two_ne_zero hz.ne']
    unfold swept
    ring
  -- Further out nothing gets large. The angle is written so that it goes on beyond where light comes.
  let S : ℝ → ℝ → ℝ := fun z y => 2 / √(max (slope (2 / 3 - z) (min (y ^ 2) (2 / 3 - z))) (a ^ 2 / 9))
  have Sc : Continuous (Function.uncurry S) := by
    have low : (0 : ℝ) < a ^ 2 / 9 := by positivity
    refine continuous_const.div ?_ fun p => (sqrt_pos.mpr (low.trans_le (le_max_right _ _))).ne'
    unfold slope
    fun_prop
  have is : ∀ z y, 0 ≤ z → z ≤ 1 / 18 → a ≤ y → S z y = pays (2 / 3 - z) y := fun z y h h1 hy => by
    have y2 : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ a0.le hy 2
    have w0 : a ^ 2 ≤ min (y ^ 2) (2 / 3 - z) := le_min y2 (by linarith)
    have w1 : min (y ^ 2) (2 / 3 - z) ≤ 2 / 3 := (min_le_right _ _).trans (by linarith)
    have : a ^ 2 / 9 ≤ slope (2 / 3 - z) (min (y ^ 2) (2 / 3 - z)) := by
      generalize min (y ^ 2) (2 / 3 - z) = w at w0 w1 ⊢
      have w2 : 0 ≤ w := (sq_nonneg a).trans w0
      rcases h.eq_or_lt with h | h
      · rw [← h, sub_zero, slope_edge]; nlinarith
      · linarith [slope_big h h1 w2 w1]
    simp only [S, pays, max_eq_left this]
  have outer : Tendsto (fun z => ∫ y in a..√(2 / 3 - z - us), pays (2 / 3 - z) y) (𝓝[>] 0) (𝓝 (∫ y in a..Y, pays (2 / 3) y)) := by
    have c : Continuous fun z : ℝ => ∫ y in a..√(2 / 3 - z - us), S z y :=
      continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := a) (f := S) Sc
        (s := fun z : ℝ => √(2 / 3 - z - us)) (by fun_prop)
    have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : ∫ y in a..√(2 / 3 - 0 - us), S 0 y = ∫ y in a..Y, pays (2 / 3) y := by
      rw [sub_zero, ← hY]
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le aY.le] at hy
      simpa using is 0 y le_rfl (by norm_num) hy.1
    rw [e] at t
    refine t.congr' ?_
    have toY : Tendsto (fun z : ℝ => √(2 / 3 - z - us)) (𝓝[>] 0) (𝓝 Y) := by
      have : ContinuousAt (fun z : ℝ => √(2 / 3 - z - us)) 0 := by fun_prop
      simpa [hY] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [near, toY.eventually (lt_mem_nhds aY)] with z h hh
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hh.le] at hy
    exact is z y h.1.le h.2 hy.1
  rw [far_sum a0 Y0 (by linarith) (by linarith)] at outer
  have v : 3 * log 2 + log (2 / 3 - us) - 2 * log (1 + √(1 / 3 + us)) =
      2 * log 2 - 2 * log (1 + √(1 - a ^ 2)) + (2 * log (2 * a) - log 2) +
        ((2 * log Y - 2 * log (1 + √(1 - Y ^ 2))) - (2 * log a - 2 * log (1 + √(1 - a ^ 2)))) := by
    have e1 : 1 - Y ^ 2 = 1 / 3 + us := by rw [Y2]; ring
    have e2 : log (2 / 3 - us) = 2 * log Y := by rw [← Y2, log_pow]; norm_num
    rw [e1, e2, log_mul two_ne_zero a0.ne']
    ring
  rw [v]
  refine (inner.add outer).congr' ?_
  filter_upwards [near] with z h
  have := integral_add_adjacent_intervals (ints z h.1 h.2 0 a) (ints z h.1 h.2 a √(2 / 3 - z - us))
  unfold swept
  linarith

/-- Darwin's number. Light from far away that turns by `around 0 0 m` in all, passes further out than the edge of the dark by a part of
it that is `216 (7 - 4 √3)` times `e ^ (- around 0 0 m)`, the more exactly the more it turns. -/
theorem darwin : Tendsto (fun z => (passes (2 / 3 - z) / passes (2 / 3) - 1) * exp (around 0 0 (2 / 3 - z))) (𝓝[>] 0)
    (𝓝 (216 * (7 - 4 * √3))) := by
  have b : bend (2 / 3 : ℝ) = 4 / 27 := by unfold bend; norm_num
  have b0 : 0 < √(bend (2 / 3)) := sqrt_pos.mpr (by rw [b]; norm_num)
  let f : ℝ → ℝ := fun z => (1 - z) / (√(bend (2 / 3 - z)) * (√(bend (2 / 3 - z)) + √(bend (2 / 3))))
  have f0 : f 0 = 27 / 8 := by
    have := sq_sqrt (show (0 : ℝ) ≤ bend (2 / 3) by rw [b]; norm_num)
    simp only [f, sub_zero]
    rw [← two_mul, mul_left_comm, ← sq, this, b]
    norm_num
  have F : Tendsto f (𝓝[>] 0) (𝓝 (27 / 8)) := by
    have d0 : √(bend (2 / 3 - 0)) * (√(bend (2 / 3 - 0)) + √(bend (2 / 3))) ≠ 0 := by
      rw [sub_zero]; exact (mul_pos b0 (add_pos b0 b0)).ne'
    have n : ContinuousAt (fun z : ℝ => 1 - z) 0 := by fun_prop
    have d : ContinuousAt (fun z : ℝ => √(bend (2 / 3 - z)) * (√(bend (2 / 3 - z)) + √(bend (2 / 3)))) 0 := by
      unfold bend; fun_prop
    have := (n.div d d0).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [← f0]
    exact this
  have l := leg le_rfl (by norm_num : (0 : ℝ) < 2 / 3)
  have L := (continuous_exp.tendsto _).comp (l.add l)
  have v : exp (3 * log 2 + log (2 / 3 - 0) - 2 * log (1 + √(1 / 3 + 0)) + (3 * log 2 + log (2 / 3 - 0) - 2 * log (1 + √(1 / 3 + 0)))) * (27 / 8) =
      216 * (7 - 4 * √3) := by
    have t0 : 0 < √(3 : ℝ) := by positivity
    have t2 : √(3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have e : √(1 / 3 + 0 : ℝ) = √3 / 3 := by
      rw [add_zero, sqrt_div zero_le_one, sqrt_one]
      field_simp
      linarith
    have p : (0 : ℝ) < 1 + √3 / 3 := by positivity
    have q : 3 * log 2 + log (2 / 3 - 0) - 2 * log (1 + √3 / 3) + (3 * log 2 + log (2 / 3 - 0) - 2 * log (1 + √3 / 3)) =
        log ((2 ^ 3 * (2 / 3)) ^ 2 / (1 + √3 / 3) ^ 4) := by
      rw [log_div (by norm_num) (by positivity), log_pow, log_pow, log_mul (by norm_num) (by norm_num), log_pow, sub_zero]
      push_cast
      ring
    rw [e, q, exp_log (by positivity)]
    generalize √(3 : ℝ) = t at t0 t2 p ⊢
    have s2 : (1 + t / 3) ^ 2 = 4 / 3 + 2 / 3 * t := by linear_combination t2 / 9
    have s4 : (1 + t / 3) ^ 4 = 28 / 9 + 16 / 9 * t := by
      have : (1 + t / 3) ^ 4 = ((1 + t / 3) ^ 2) ^ 2 := by ring
      rw [this, s2]
      linear_combination 4 / 9 * t2
    have s0 : (0 : ℝ) < 28 / 9 + 16 / 9 * t := by positivity
    rw [s4, div_mul_eq_mul_div, div_eq_iff s0.ne']
    linear_combination 1536 * t2
  have := L.mul F
  rw [v] at this
  refine this.congr' ?_
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < 2 / 3 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [near, self_mem_nhdsWithin] with z h h0
  have h0 : 0 < z := h0
  have b1 : 0 < √(bend (2 / 3 - z)) := by
    refine sqrt_pos.mpr ?_
    have e : bend (2 / 3 - z) = (2 / 3 - z) ^ 2 * (1 / 3 + z) := by unfold bend; ring
    rw [e]
    have : 0 < 2 / 3 - z := by linarith
    positivity
  have e : passes (2 / 3 - z) / passes (2 / 3) - 1 = z ^ 2 * f z := by
    have s := beside h0 h
    have p : 0 < passes (2 / 3) := one_div_pos.mpr b0
    rw [div_sub_one p.ne', s]
    simp only [f, passes]
    field_simp
  have g : exp (swept (2 / 3 - z) √(2 / 3 - z - 0) + log z + (swept (2 / 3 - z) √(2 / 3 - z - 0) + log z)) =
      z ^ 2 * exp (around 0 0 (2 / 3 - z)) := by
    unfold around
    rw [add_add_add_comm, exp_add, exp_add (log z), exp_log h0]
    ring
  simp only [Function.comp_apply]
  rw [g, e]
  ring

end BlackHole
