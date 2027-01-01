import BlackHole.Again

/-!
How much thinner each picture of the same thing is than the one before. `without_end` says that everything around the hole is seen again and
again; here is by which law: with each half turn more that light goes round, it passes `e ^ π` times nearer to the edge of the dark, 23.14 times.
Whoever looks closer at the edge by that much sees the same rings again, whatever there is to see and wherever they stand: `ring_law`.

That it is so has long been known (Darwin 1959; Luminet 1979; Johnson and others 2020, who hope to measure it), by an expansion for light that
comes near the edge. Here it is proved as a limit, from `around`, the exact angle by which light turns.

The angle is compared with one that can be summed up, `∫ 2 / sqrt (2 z + y²)`, where `z` is how much 1 over how far out the light gets falls short
of 2/3. That one grows as `-log z`. What is between the two stays less than 6 however near the light comes, so it has a limit too.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

theorem slope_near (z w : ℝ) : slope (2 / 3 - z) w = (2 * z + w) - (3 * z ^ 2 + 3 * z * w + w ^ 2) := by
  unfold slope; ring

theorem slope_big {z w : ℝ} (hz : 0 < z) (hz1 : z ≤ 1 / 18) (hw : 0 ≤ w) (hw1 : w ≤ 2 / 3) :
    (2 * z + w) / 9 ≤ slope (2 / 3 - z) w := by
  rw [slope_near]
  nlinarith [mul_nonneg hz.le (by linarith : 0 ≤ 1 / 18 - z), mul_nonneg hw (by linarith : 0 ≤ 1 / 18 - z),
    mul_nonneg hw (by linarith : 0 ≤ 2 / 3 - w)]

/-- The angle that can be summed up. -/
theorem plain_sum {z : ℝ} (hz : 0 < z) (Y : ℝ) :
    ∫ y in (0 : ℝ)..Y, 2 / √(2 * z + y ^ 2) = 2 * log (Y + √(2 * z + Y ^ 2)) - log (2 * z) := by
  have hp : ∀ y : ℝ, 0 < 2 * z + y ^ 2 := fun y => by positivity
  have hs : ∀ y : ℝ, 0 < y + √(2 * z + y ^ 2) := fun y => by
    have : |y| < √(2 * z + y ^ 2) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    linarith [neg_abs_le y]
  have hd : ∀ y ∈ uIcc 0 Y, HasDerivAt (fun y => 2 * log (y + √(2 * z + y ^ 2))) (2 / √(2 * z + y ^ 2)) y := fun y _ => by
    have a : HasDerivAt (fun y : ℝ => 2 * z + y ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_add (2 * z)
    have r : HasDerivAt (fun y : ℝ => y + √(2 * z + y ^ 2)) (1 + 2 * y / (2 * √(2 * z + y ^ 2))) y :=
      (hasDerivAt_id' y).add (a.sqrt (hp y).ne')
    refine ((r.log (hs y).ne').const_mul 2).congr_deriv ?_
    have b : √(2 * z + y ^ 2) ≠ 0 := (sqrt_pos.mpr (hp y)).ne'
    have c : y + √(2 * z + y ^ 2) ≠ 0 := (hs y).ne'
    field_simp
    ring
  have hc : Continuous fun y : ℝ => 2 / √(2 * z + y ^ 2) :=
    continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (hp y)).ne'
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have e : √(2 * z + 0 ^ 2) = √(2 * z) := by norm_num
  rw [zero_add, e, log_sqrt (by positivity)]
  ring

/-- The two angles are never far from each other. -/
theorem gap_small {z y : ℝ} (hz : 0 < z) (hz1 : z ≤ 1 / 18) (hy : y ^ 2 ≤ 2 / 3) :
    ‖2 / √(slope (2 / 3 - z) (y ^ 2)) - 2 / √(2 * z + y ^ 2)‖ ≤ 6 := by
  have hG : 0 < 2 * z + y ^ 2 := by positivity
  have hS := slope_big hz hz1 (sq_nonneg y) hy
  have hS0 : 0 < slope (2 / 3 - z) (y ^ 2) := by linarith [div_pos hG (by norm_num : (0 : ℝ) < 9)]
  have hE := slope_near z (y ^ 2)
  have p0 := sqrt_pos.mpr hS0
  have q0 := sqrt_pos.mpr hG
  have p2 := sq_sqrt hS0.le
  have q2 := sq_sqrt hG.le
  generalize √(slope (2 / 3 - z) (y ^ 2)) = p at p0 p2 ⊢
  generalize √(2 * z + y ^ 2) = q at q0 q2 ⊢
  have q1 : q ≤ 1 := by nlinarith
  have pq : p ≤ q := by
    have : p ^ 2 ≤ q ^ 2 := by rw [p2, q2, hE]; nlinarith [sq_nonneg z, mul_nonneg hz.le (sq_nonneg y), sq_nonneg (y ^ 2)]
    exact (pow_le_pow_iff_left₀ p0.le q0.le two_ne_zero).mp this
  have p3 : q ≤ 3 * p := by
    have : q ^ 2 ≤ (3 * p) ^ 2 := by rw [mul_pow, p2, q2]; linarith
    exact (pow_le_pow_iff_left₀ q0.le (by linarith) two_ne_zero).mp this
  have d : q - p ≤ q ^ 3 := by
    have a : (q - p) * (q + p) ≤ (q ^ 2) ^ 2 := by
      have : (q - p) * (q + p) = q ^ 2 - p ^ 2 := by ring
      rw [this, p2, q2, hE]
      nlinarith [sq_nonneg z, mul_nonneg hz.le (sq_nonneg y)]
    have b : (q - p) * q ≤ q ^ 3 * q := by nlinarith [mul_nonneg (sub_nonneg.mpr pq) p0.le]
    exact le_of_mul_le_mul_right b q0
  have e : 2 / p - 2 / q = 2 * (q - p) / (p * q) := by field_simp
  have pp := mul_pos p0 q0
  rw [e, norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) pp.le), div_le_iff₀ pp]
  have f : q ^ 3 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
  nlinarith [mul_le_mul_of_nonneg_right p3 q0.le]

theorem pays_near {z y : ℝ} (hy : y ^ 2 ≤ 2 / 3 - z) : pays (2 / 3 - z) y = 2 / √(slope (2 / 3 - z) (y ^ 2)) := by
  rw [pays, min_eq_left hy]

/-- What is between them has a limit. -/
theorem gap_limit {Y : ℝ} (hY : 0 ≤ Y) (hY1 : Y ^ 2 < 2 / 3) :
    Tendsto (fun z => ∫ y in (0 : ℝ)..Y, (pays (2 / 3 - z) y - 2 / √(2 * z + y ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..Y, (pays (2 / 3) y - 2 / √(y ^ 2)))) := by
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ 1 / 18 ∧ Y ^ 2 ≤ 2 / 3 - z := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min (1 / 18) (2 / 3 - Y ^ 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, by linarith [b.2]⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 6) ?_ ?_ (by simp) ?_
  · filter_upwards [near] with z h
    have c1 : Continuous (pays (2 / 3 - z)) := pays_continuous (by linarith [h.2.1]) (by linarith [h.1])
    have c2 : Continuous fun y : ℝ => 2 / √(2 * z + y ^ 2) :=
      continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (by have := h.1; positivity)).ne'
    exact (c1.sub c2).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    rw [pays_near (this.trans h.2.2)]
    exact gap_small h.1 h.2.1 (this.trans hY1.le)
  · refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have h1 : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    have h2 : 0 < y ^ 2 := by have := hy.1; positivity
    have h3 : 0 < slope (2 / 3) (min (y ^ 2) (2 / 3)) := by
      rw [min_eq_left (by linarith)]
      have : slope (2 / 3) (y ^ 2) = y ^ 2 * (1 - y ^ 2) := by unfold slope; ring
      rw [this]
      exact mul_pos h2 (by linarith)
    have c1 : ContinuousAt (fun z : ℝ => 2 / √(slope (2 / 3 - z) (min (y ^ 2) (2 / 3 - z)))) 0 := by
      refine continuousAt_const.div ?_ (by simpa using (sqrt_pos.mpr h3).ne')
      unfold slope
      fun_prop
    have c2 : ContinuousAt (fun z : ℝ => 2 / √(2 * z + y ^ 2)) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [mul_zero, zero_add]
      exact (sqrt_pos.mpr h2).ne'
    have t : Tendsto (fun z : ℝ => 2 / √(slope (2 / 3 - z) (min (y ^ 2) (2 / 3 - z))) - 2 / √(2 * z + y ^ 2)) (𝓝[>] 0)
        (𝓝 (2 / √(slope (2 / 3 - 0) (min (y ^ 2) (2 / 3 - 0))) - 2 / √(2 * 0 + y ^ 2))) :=
      (c1.sub c2).tendsto.mono_left nhdsWithin_le_nhds
    simpa [pays] using t

/-- One leg of the way: from how far out light comes in, or to where it goes out, does not tell how fast the angle grows. -/
theorem leg_limit {us : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) :
    ∃ c, Tendsto (fun z => swept (2 / 3 - z) √(2 / 3 - z - us) + log z) (𝓝[>] 0) (𝓝 c) := by
  set Y := √(2 / 3 - us) with hY
  have Y0 : 0 < Y := sqrt_pos.mpr (by linarith)
  have Y2 : Y ^ 2 = 2 / 3 - us := sq_sqrt (by linarith)
  have hc := gap_limit Y0.le (by linarith)
  generalize (∫ y in (0 : ℝ)..Y, (pays (2 / 3) y - 2 / √(y ^ 2))) = c at hc
  have toY : Tendsto (fun z : ℝ => √(2 / 3 - z - us)) (𝓝[>] 0) (𝓝 Y) := by
    have : ContinuousAt (fun z : ℝ => √(2 / 3 - z - us)) 0 := by fun_prop
    simpa [hY] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ 1 / 18 ∧ z ≤ us := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min (1 / 18) us :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) hs))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, b.2.le⟩
  have ints : ∀ z, 0 < z → z ≤ 1 / 18 → ∀ a b, IntervalIntegrable (pays (2 / 3 - z)) volume a b := fun z h h1 a b =>
    (pays_continuous (by linarith) (by linarith)).intervalIntegrable a b
  -- To the end that stays where it is.
  have fixed : Tendsto (fun z => swept (2 / 3 - z) Y + log z) (𝓝[>] 0) (𝓝 (c + 2 * log (2 * Y) - log 2)) := by
    have l : Tendsto (fun z : ℝ => 2 * log (Y + √(2 * z + Y ^ 2)) - log 2) (𝓝[>] 0) (𝓝 (2 * log (2 * Y) - log 2)) := by
      have : ContinuousAt (fun z : ℝ => 2 * log (Y + √(2 * z + Y ^ 2)) - log 2) 0 := by
        have h : Y + √(2 * 0 + Y ^ 2) ≠ 0 := by positivity
        fun_prop (disch := assumption)
      have e : 2 * log (Y + √(2 * 0 + Y ^ 2)) - log 2 = 2 * log (2 * Y) - log 2 := by
        rw [mul_zero, zero_add, sqrt_sq Y0.le, two_mul Y]
      rw [← e]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have s := hc.add l
    rw [← add_sub_assoc] at s
    refine s.congr' ?_
    filter_upwards [near] with z h
    have hz := h.1
    have c2 : Continuous fun y : ℝ => 2 / √(2 * z + y ^ 2) :=
      continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (by positivity)).ne'
    rw [integral_sub (ints z h.1 h.2.1 _ _) (c2.intervalIntegrable _ _), plain_sum hz, log_mul two_ne_zero hz.ne']
    unfold swept
    ring
  -- The little that is left between that and where it ends goes away.
  have rest : Tendsto (fun z => swept (2 / 3 - z) √(2 / 3 - z - us) - swept (2 / 3 - z) Y) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun z : ℝ => 12 / Y * |√(2 / 3 - z - us) - Y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((toY.sub_const Y).abs).const_mul (12 / Y)
    refine squeeze_zero_norm' ?_ b
    filter_upwards [near, toY.eventually (lt_mem_nhds (by linarith : Y / 2 < Y))] with z h hh
    have le : √(2 / 3 - z - us) ≤ Y := sqrt_le_sqrt (by linarith [h.1])
    have e : swept (2 / 3 - z) √(2 / 3 - z - us) - swept (2 / 3 - z) Y = ∫ y in Y..√(2 / 3 - z - us), pays (2 / 3 - z) y :=
      integral_interval_sub_left (ints z h.1 h.2.1 _ _) (ints z h.1 h.2.1 _ _)
    rw [e]
    refine norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_comm, uIoc_of_le le] at hy
    have y0 : 0 < y := by linarith [hy.1]
    have y2 : y ^ 2 ≤ 2 / 3 - us := by rw [← Y2]; exact pow_le_pow_left₀ y0.le hy.2 2
    rw [pays_near (by linarith [h.2.2])]
    have big := slope_big h.1 h.2.1 (sq_nonneg y) (by linarith)
    have low : y / 3 ≤ √(slope (2 / 3 - z) (y ^ 2)) := by
      refine le_sqrt_of_sq_le ?_
      have := h.1
      linarith [(by ring : (y / 3) ^ 2 = y ^ 2 / 9)]
    have p : 0 < √(slope (2 / 3 - z) (y ^ 2)) := by linarith
    rw [norm_eq_abs, abs_of_pos (div_pos two_pos p), div_le_div_iff₀ p Y0]
    nlinarith [hy.1]
  refine ⟨_, (fixed.add rest).congr fun z => ?_⟩
  ring

/-- By how much light turns, for how near it comes to 1.5 radii: with the logarithm of it, and nothing that grows besides. -/
theorem around_limit {us ue : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he : 0 < ue) (he1 : ue < 2 / 3) :
    ∃ c, Tendsto (fun z => around us ue (2 / 3 - z) + 2 * log z) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨a, ha⟩ := leg_limit hs hs1
  obtain ⟨b, hb⟩ := leg_limit he he1
  refine ⟨a + b, (ha.add hb).congr fun z => ?_⟩
  unfold around
  ring

/-- How far aside of the hole light would pass, if it went straight, that comes as near as where `u` is `m`. An eye far away sees
it that far from the middle of the dark. The edge is that of 2/3, half the root of 27 (`Light.lean`). -/
noncomputable def passes (m : ℝ) : ℝ := 1 / √(bend m)

theorem bend_near (z : ℝ) : bend (2 / 3 - z) = bend (2 / 3) - z ^ 2 * (1 - z) := by unfold bend; ring

/-- How far from the edge that is: with the square of `z`. -/
theorem beside {z : ℝ} (hz : 0 < z) (hz1 : z < 2 / 3) :
    passes (2 / 3 - z) - passes (2 / 3) =
      z ^ 2 * ((1 - z) / (√(bend (2 / 3 - z)) * √(bend (2 / 3)) * (√(bend (2 / 3 - z)) + √(bend (2 / 3))))) := by
  have b0 : 0 < bend (2 / 3 : ℝ) := by unfold bend; norm_num
  have b1 : 0 < bend (2 / 3 - z) := by
    have : bend (2 / 3 - z) = (2 / 3 - z) ^ 2 * (1 / 3 + z) := by unfold bend; ring
    rw [this]
    have : 0 < 2 / 3 - z := by linarith
    positivity
  have p := sqrt_pos.mpr b1
  have q := sqrt_pos.mpr b0
  have e : √(bend (2 / 3)) ^ 2 - √(bend (2 / 3 - z)) ^ 2 = z ^ 2 * (1 - z) := by
    rw [sq_sqrt b0.le, sq_sqrt b1.le, bend_near]; ring
  unfold passes
  generalize √(bend (2 / 3 - z)) = x at p e ⊢
  generalize √(bend (2 / 3)) = y at q e ⊢
  rw [← mul_div_assoc, ← e]
  field_simp
  ring

/-- They come as near to 2/3 as one likes, as below any less than that there is a most by which light turns. -/
theorem comes_near {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us)
    (h1 : ∀ k, us < m k) (h2 : ∀ k, ue < m k) (h3 : ∀ k, m k < 2 / 3) (h4 : ∀ k : ℕ, around us ue (m k) = ψ + π * k) :
    Tendsto (fun k => 2 / 3 - m k) atTop (𝓝[>] 0) := by
  have lo0 : 0 < max us ue := lt_max_of_lt_left hs
  have lim : Tendsto m atTop (𝓝 (2 / 3)) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun k => (h3 k).trans ha⟩
    have hb := around_continuous (us := us) (ue := ue) (hi := a) lo0 ha
    obtain ⟨B, hB⟩ := (isCompact_range hb).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt ((B - ψ) / π)
    filter_upwards [eventually_ge_atTop n] with k hk
    by_contra hc
    have : around us ue (m k) ≤ B := hB ⟨⟨m k, max_le (h1 k).le (h2 k).le, not_lt.mp hc⟩, rfl⟩
    rw [h4] at this
    have a1 := (div_lt_iff₀ pi_pos).mp hn
    have a2 : (n : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pi_pos]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => sub_pos.mpr (h3 k)⟩
  have := lim.const_sub (2 / 3)
  rwa [sub_self] at this

/-- Each picture of the same thing is seen `e ^ π` times nearer to the edge of the dark than the one before, the more exactly the
nearer they are. The pictures are those by light that turns by `ψ`, `ψ + π`, `ψ + 2 π` and so on from there to the eye: on one
side of the hole and the other in turn. Neither where the thing is, nor the eye, nor `ψ` is in it. -/
theorem ring_law {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he : 0 < ue) (he1 : ue < 2 / 3)
    (h1 : ∀ k, us < m k) (h2 : ∀ k, ue < m k) (h3 : ∀ k, m k < 2 / 3) (h4 : ∀ k : ℕ, around us ue (m k) = ψ + π * k) :
    Tendsto (fun k => (passes (m (k + 1)) - passes (2 / 3)) / (passes (m k) - passes (2 / 3))) atTop (𝓝 (exp (-π))) := by
  set z : ℕ → ℝ := fun k => 2 / 3 - m k with hz
  have z0 : ∀ k, 0 < z k := fun k => by have := h3 k; simp only [hz]; linarith
  have z1 : ∀ k, z k < 2 / 3 := fun k => by have := hs.trans (h1 k); simp only [hz]; linarith
  have mz : ∀ k, m k = 2 / 3 - z k := fun k => by simp only [hz]; ring
  have zw : Tendsto z atTop (𝓝[>] 0) := comes_near hs h1 h2 h3 h4
  have zl : Tendsto z atTop (𝓝 0) := zw.mono_right nhdsWithin_le_nhds
  obtain ⟨c, hc⟩ := around_limit hs hs1 he he1
  have L := hc.comp zw
  have D : Tendsto (fun k => log (z (k + 1)) - log (z k)) atTop (𝓝 (-π / 2)) := by
    have := (((L.comp (tendsto_add_atTop_nat 1)).sub L).sub_const π).div_const 2
    rw [sub_self, zero_sub] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, ← mz, h4]
    push_cast
    ring
  have R : Tendsto (fun k => (z (k + 1) / z k) ^ 2) atTop (𝓝 (exp (-π))) := by
    have := ((continuous_exp.tendsto _).comp D).pow 2
    rw [← exp_natCast_mul] at this
    refine (this.congr fun k => ?_).trans (le_of_eq ?_)
    · simp only [Function.comp_apply]
      rw [exp_sub, exp_log (z0 _), exp_log (z0 _)]
    · congr 2; push_cast; ring
  let f : ℝ → ℝ := fun z => (1 - z) / (√(bend (2 / 3 - z)) * √(bend (2 / 3)) * (√(bend (2 / 3 - z)) + √(bend (2 / 3))))
  have b0 : 0 < √(bend (2 / 3)) := sqrt_pos.mpr (by unfold bend; norm_num)
  have d0 : 0 < √(bend (2 / 3 - 0)) * √(bend (2 / 3)) * (√(bend (2 / 3 - 0)) + √(bend (2 / 3))) := by
    rw [sub_zero]; exact mul_pos (mul_pos b0 b0) (add_pos b0 b0)
  have fc : ContinuousAt f 0 := by
    have n : ContinuousAt (fun z : ℝ => 1 - z) 0 := by fun_prop
    have d : ContinuousAt (fun z : ℝ => √(bend (2 / 3 - z)) * √(bend (2 / 3)) * (√(bend (2 / 3 - z)) + √(bend (2 / 3)))) 0 := by
      unfold bend; fun_prop
    exact n.div d d0.ne'
  have f0 : f 0 ≠ 0 := (div_pos (by norm_num) d0).ne'
  have F : Tendsto (fun k => f (z (k + 1)) / f (z k)) atTop (𝓝 1) := by
    have a := fc.tendsto.comp zl
    have := (a.comp (tendsto_add_atTop_nat 1)).div a f0
    rwa [div_self f0] at this
  have := R.mul F
  rw [mul_one] at this
  refine this.congr fun k => ?_
  rw [mz k, mz (k + 1), beside (z0 k) (z1 k), beside (z0 (k + 1)) (z1 (k + 1)), div_pow, div_mul_div_comm]

/-- There are such pictures, from some number of turns on, of everything. -/
theorem rings_are {us ue : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he1 : ue < 2 / 3) :
    ∃ ψ, ∃ m : ℕ → ℝ, ∀ k : ℕ, us < m k ∧ ue < m k ∧ m k < 2 / 3 ∧ around us ue (m k) = ψ + π * k := by
  obtain ⟨A, hA⟩ := by_any_angle hs hs1 he1
  choose m hm using fun k : ℕ => hA (A + π * k) (by have := mul_nonneg pi_pos.le k.cast_nonneg; linarith)
  exact ⟨A, m, hm⟩

end BlackHole
