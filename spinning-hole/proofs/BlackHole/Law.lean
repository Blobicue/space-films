import BlackHole.Alike

/-!
The law between the two laws of the rings, for light in the plane of the gas that goes the way the hole turns. With `κ` for how little the hole lacks of the
fastest, `√(1 - 4a²)`, and light that passes `β` outside of the edge of the dark and turns by `T` in all on its way in and out again, `κ T` is
`log (1 + √3 κ / β)`, but for a part of it as small as one likes and a fixed number times `κ` (`one_law`). The bounds are the same for every nearly fastest
hole and all the light close to the edge. So `β` is `√3 κ / (e ^ (κ T) - 1)` (`every_ring`): as long as `κ T` is small that is `√3 / T`, the slow law of the
fastest hole, and when it is large each ring is `e ^ (-κ θ)` times as far from the edge as the last.

The formula is in Chowdhury, arXiv 2610.02900, and González-Moya, Övgün and Saavedra, arXiv 2610.21848 (both October 2026). There it is found by matching what
holds near the horizon to what holds further out, for a fixed `n κ`, and tried out in numbers. Here it is proved, for this light, with bounds that hold from
one end to the other. `as_in_the_papers` says it in their units.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

theorem from_region {P : ℝ × ℝ × ℝ → Prop} (H : ∀ᶠ x in region, P x) :
    ∃ h, 0 < h ∧ ∀ ν s y, 0 < ν → ν < s → s < h → |y| < h → P (ν, s, y) := by
  unfold region at H
  rw [eventually_inf_principal] at H
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨ε, ε0, fun ν s y a b c d => hε ?_ ⟨a, b⟩⟩
  have s0 := a.trans b
  rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
  refine max_lt ?_ (max_lt ?_ ?_)
  · change |ν| < ε
    rw [abs_of_pos a]; exact b.trans c
  · change |s| < ε
    rw [abs_of_pos s0]; exact c
  · exact d

section
variable {ν s : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10) (s0 : ν < s) (s1 : s < 1 / 10)
include n0 n1 s0 s1

theorem sizes : 2 / 5 ≤ hole ν ∧ hole ν ≤ 1 / 2 ∧ root ν s ≤ 1 / 10 ∧ 2 / 5 ≤ side ν s ∧ side ν s ≤ 1 := by
  obtain ⟨l1, l2⟩ := lack_small n0 n1
  have a0 := hole_pos n0 n1
  obtain ⟨r1, r2⟩ := root_sq n0 n1 s0 s1
  obtain ⟨e, S0⟩ := side_eq n0 n1 s0 s1
  have m1 : 19 / 10 < 2 - s := by linarith
  have m2 : 2 - s < 2 := by linarith
  have v : ν ^ 2 ≤ 1 / 100 := by nlinarith
  have A1 : 2 / 5 ≤ hole ν := by nlinarith
  have A2 : hole ν ≤ 1 / 2 := by nlinarith
  have R : root ν s ≤ 1 / 10 := by
    have : 0 ≤ (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 := by positivity
    nlinarith
  have t1 : 3 / 2 ≤ 2 * hole ν * (2 - s) + root ν s := by nlinarith
  have t2 : 2 * hole ν * (2 - s) + root ν s ≤ 21 / 10 := by nlinarith
  have q1 : 2 ≤ (2 - s) * (2 * hole ν * (2 - s) + root ν s) := by nlinarith
  have q2 : (2 - s) * (2 * hole ν * (2 - s) + root ν s) ≤ 5 := by nlinarith
  refine ⟨A1, A2, R, ?_, ?_⟩ <;> nlinarith

theorem far_pos : 0 < far ν s := by
  obtain ⟨_, l2⟩ := lack_small n0 n1
  have a0 := hole_pos n0 n1
  have r2 := (root_sq n0 n1 s0 s1).2
  have s2 : 0 < s := n0.trans s0
  have m : 0 < 2 - s := by linarith
  have c : 0 < 2 - ν := by linarith
  have j : 0 < jj ν s := by
    unfold jj
    have : 0 ≤ 2 * (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 := by positivity
    nlinarith
  have g : 0 < gg ν s := by
    unfold gg
    have h1 : s ^ 2 ≤ s / 10 := by nlinarith
    have h2 : s * ν ≤ s / 10 := by nlinarith
    have h3 : ν ^ 2 ≤ ν / 10 := by nlinarith
    have h4 : ν ^ 2 * s ^ 2 ≤ s / 10 := by
      have : ν ^ 2 ≤ 1 := by nlinarith
      have : ν ^ 2 * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      linarith
    have h5 : 0 ≤ ν * s * (s + ν) := by positivity
    linarith
  rw [far_is n0 n1 s0 s1 (by positivity)]
  have := sub_pos.mpr s0
  positivity

theorem under_pos {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 2 - s) :
    0 < under_turning √(4 - 2 * ν) (s - ν) w ∧ 4 / 25 * w ≤ under_turning √(4 - 2 * ν) (s - ν) w := by
  obtain ⟨A1, _, _, S1, _⟩ := sizes n0 n1 s0 s1
  have f := far_pos n0 n1 s0 s1
  have r2 := (root_sq n0 n1 s0 s1).2
  have q := side_quad n0 n1 s0 s1
  have t := side_turn n0 n1 s0 s1
  have m : 0 < 2 - s := by linarith
  have e : under_turning √(4 - 2 * ν) (s - ν) w = side ν s * hole ν * w +
      (far ν s * ((2 - s - w) / (2 - s)) + w * (side ν s * (root ν s / (2 * (2 - s)))) + side ν s ^ 2 * w * (2 - s - w)) := by
    have fm : far ν s * ((2 - s - w) / (2 - s)) = far ν s - w * (far ν s / (2 - s)) := by field_simp
    have fd : far ν s / (2 - s) = 2 * (side ν s ^ 2 * (1 - (2 - s)) + 2 * hole ν * side ν s) - side ν s ^ 2 * (2 - s) := by
      rw [div_eq_iff m.ne']
      unfold far
      rw [sub_eq_iff_eq_add, div_eq_iff m.ne']
      linear_combination (-2 : ℝ) * q
    rw [under_is n0 n1 s0 s1, fm, fd, ← t]
    ring
  have m' : 0 ≤ 2 - s - w := by linarith
  have SA : 4 / 25 ≤ side ν s * hole ν := by nlinarith
  have w1 : 4 / 25 * w ≤ side ν s * hole ν * w := by gcongr
  have b1 : 0 ≤ far ν s * ((2 - s - w) / (2 - s)) := by positivity
  have b2 : 0 ≤ w * (side ν s * (root ν s / (2 * (2 - s)))) := by positivity
  have b3 : 0 ≤ side ν s ^ 2 * w * (2 - s - w) := by positivity
  rw [e]
  refine ⟨?_, by linarith⟩
  rcases h0.eq_or_lt with z | z
  · have : 0 < far ν s * ((2 - s - w) / (2 - s)) := by rw [← z, sub_zero, div_self m.ne', mul_one]; exact f
    linarith
  · linarith

theorem way_continuous {R : ℝ} (hR : R ^ 2 ≤ 2 - s) : ContinuousOn (way ν s) (Icc 0 R) := by
  have s2 : 0 < s := n0.trans s0
  have inn : ∀ y ∈ Icc 0 R, y ^ 2 ≤ 2 - s := fun y hy => (pow_le_pow_left₀ hy.1 hy.2 2).trans hR
  have e : ∀ y, way ν s y = 2 * (4 * (root ν s / (2 * (2 - s)) + side ν s * y ^ 2) /
      ((s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2)) /
      √(far ν s + (side ν s * (3 * side ν s * (2 - s) - side ν s - 2 * hole ν) - side ν s ^ 2 * y ^ 2) * y ^ 2) := fun y => by
    unfold way
    rw [over_is n0 n1 s0 s1, under_is n0 n1 s0 s1]
  refine ContinuousOn.congr ?_ fun y _ => e y
  have c1 : Continuous fun y : ℝ => 4 * (root ν s / (2 * (2 - s)) + side ν s * y ^ 2) := by fun_prop
  have c2 : Continuous fun y : ℝ => (s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2 := by fun_prop
  have c3 : Continuous fun y : ℝ =>
      √(far ν s + (side ν s * (3 * side ν s * (2 - s) - side ν s - 2 * hole ν) - side ν s ^ 2 * y ^ 2) * y ^ 2) := by fun_prop
  refine ((c1.continuousOn.div c2.continuousOn fun y hy => ?_).const_mul 2 |>.div c3.continuousOn fun y hy => ?_)
  · have h := outside n0 n1 s0 s1 (q := s + y ^ 2) (by nlinarith [sq_nonneg y]) (by linarith [inn y hy])
    have : 0 < s + y ^ 2 := by positivity
    have : 0 < (s + y ^ 2) ^ 2 := by positivity
    linarith
  · have h := (under_pos n0 n1 s0 s1 (sq_nonneg y) (inn y hy)).1
    rw [under_is n0 n1 s0 s1] at h
    exact (sqrt_pos.mpr h).ne'

/-- Away from the horizon light does not turn by much. -/
theorem way_far {Y y : ℝ} (Y0 : 0 < Y) (hY : Y ≤ y) (hy : y ^ 2 ≤ 2 - s) : 0 ≤ way ν s y ∧ way ν s y ≤ 600 / Y ^ 5 := by
  obtain ⟨A1, A2, R1, S1, S2⟩ := sizes n0 n1 s0 s1
  have r2 := (root_sq n0 n1 s0 s1).2
  have s2 : 0 < s := n0.trans s0
  have y0 : 0 < y := Y0.trans_le hY
  have m : 19 / 10 < 2 - s := by linarith
  have d := outside n0 n1 s0 s1 (q := s + y ^ 2) (by nlinarith [sq_nonneg y]) (by linarith)
  have d1 : Y ^ 4 / 10 ≤ (s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2 := by
    have h1 : Y ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ Y0.le hY 4
    have h2 : y ^ 4 ≤ (s + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    linarith
  have u : 2 / 5 * Y ≤ √(under_turning √(4 - 2 * ν) (s - ν) (y ^ 2)) := by
    refine le_sqrt_of_sq_le (le_trans ?_ (under_pos n0 n1 s0 s1 (sq_nonneg y) hy).2)
    nlinarith
  have n : 0 ≤ root ν s / (2 * (2 - s)) + side ν s * y ^ 2 := by positivity
  have n2 : root ν s / (2 * (2 - s)) + side ν s * y ^ 2 ≤ 3 := by
    have a : root ν s / (2 * (2 - s)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have b : side ν s * y ^ 2 ≤ 1 * 2 := mul_le_mul S2 (by linarith) (sq_nonneg _) one_pos.le
    linarith
  have o : over_turning √(4 - 2 * ν) (s - ν) (y ^ 2) ≤ 120 / Y ^ 4 := by
    rw [over_is n0 n1 s0 s1]
    calc _ ≤ 4 * 3 / (Y ^ 4 / 10) := by gcongr
      _ = _ := by field_simp; norm_num
  have o' : 0 ≤ over_turning √(4 - 2 * ν) (s - ν) (y ^ 2) := by
    rw [over_is n0 n1 s0 s1]
    exact div_nonneg (by positivity) ((by positivity : 0 ≤ Y ^ 4 / 10).trans d1)
  unfold way
  refine ⟨by positivity, ?_⟩
  calc _ ≤ 2 * (120 / Y ^ 4) / (2 / 5 * Y) := by gcongr
    _ = _ := by field_simp; norm_num

/-- That is the angle of `Turning.lean`. -/
theorem leg_way (us : ℝ) : round_leg (hole ν) us (2 - s) = ∫ y in (0 : ℝ)..√(2 - s - us), way ν s y := by
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have pp : √(4 - 2 * ν) ^ 2 / 2 - (s - ν) = 2 - s := by rw [p2]; ring
  have p3 : √(4 - 2 * ν) ^ 2 / 2 - us - (s - ν) = 2 - s - us := by rw [p2]; ring
  have h := leg_is (p := √(4 - 2 * ν)) (us := us) (z := s - ν) (by rw [pp]; exact side_quad n0 n1 s0 s1)
  rw [pp, p3] at h
  exact h.symm

omit s0 s1 in
theorem edge_is : passing (hole ν) (2 - ν) = hole ν + edge ν := by
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have q1 : 1 < √(4 - 2 * ν) := lt_sqrt_of_sq_lt (by linarith)
  have q2 : √(4 - 2 * ν) < 2 := (sqrt_lt' two_pos).mpr (by linarith)
  have h := (at_top q1 q2).2.2.2
  rw [show √(4 - 2 * ν) ^ 2 / 2 = 2 - ν by rw [p2]; ring] at h
  exact h

end

/-- One half of a way: `L` is what the law says of twice it. -/
theorem half_law {us η : ℝ} (hs : 0 ≤ us) (hs2 : us < 2) (hη : 0 < η) : ∃ h K, 0 < h ∧ h ≤ 1 / 10 ∧ 0 ≤ K ∧
    ∀ ν s, 0 < ν → ν < s → s < h → 0 < side ν s - edge ν ∧
    |2 * lack ν * round_leg (hole ν) us (2 - s) - log (1 + √3 * lack ν / (side ν s - edge ν))| ≤
      η * log (1 + √3 * lack ν / (side ν s - edge ν)) + K * lack ν := by
  obtain ⟨ε, ε0, ε1, εη⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ 7 * ε ≤ η :=
    ⟨min 1 (η / 7), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 7)]⟩
  obtain ⟨h₁, h₁0, H⟩ := from_region (((way_alike.within ε0).and (lack_alike.within ε0)).and ((law_alike.within ε0).and beside_alike.fpos))
  obtain ⟨h, h0, a1, a2, a3⟩ : ∃ h, 0 < h ∧ h ≤ h₁ ∧ h ≤ 1 / 10 ∧ h ≤ (2 - us) / 2 :=
    have : 0 < 2 - us := by linarith
    ⟨min h₁ (min (1 / 10) ((2 - us) / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = h / 2 := ⟨_, rfl⟩
  have Y0 : 0 < Y := by linarith
  have Y1 : Y ≤ 1 := by linarith
  refine ⟨h, 2400 / Y ^ 5, h0, a2, by positivity, fun ν s n0 s0 sh => ?_⟩
  have s1 : s < 1 / 10 := sh.trans_le a2
  have n1 : ν < 1 / 10 := s0.trans s1
  have at0 := H ν s 0 n0 s0 (sh.trans_le a1) (by rw [abs_zero]; exact h₁0)
  obtain ⟨⟨_, B⟩, C, D⟩ := at0
  simp only at B C D
  refine ⟨D, ?_⟩
  have P := small_is n0 s0
  have k0 := P.k_pos
  have R2 : 0 ≤ 2 - s - us := by linarith
  have Rs : √(2 - s - us) ^ 2 = 2 - s - us := sq_sqrt R2
  have YR : Y ≤ √(2 - s - us) := le_sqrt_of_sq_le (by nlinarith)
  have Rl : √(2 - s - us) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [n0.trans s0]⟩
  have con := way_continuous n0 n1 s0 s1 (R := √(2 - s - us)) (by rw [Rs]; linarith)
  have i1 : IntervalIntegrable (way ν s) volume 0 Y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Y0.le]
    exact con.mono (Icc_subset_Icc_right YR)
  have i2 : IntervalIntegrable (way ν s) volume Y √(2 - s - us) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le YR]
    exact con.mono (Icc_subset_Icc_left Y0.le)
  have near_i : IntervalIntegrable (near s (dd ν s) (4 * dd ν s - 2 * s)) volume 0 Y := P.near_continuous.intervalIntegrable _ _
  have pt : ∀ y ∈ Icc 0 Y, Within (1 + ε) (way ν s y) (2 * near s (dd ν s) (4 * dd ν s - 2 * s) y) := fun y hy =>
    (H ν s y n0 s0 (sh.trans_le a1) (by rw [abs_of_nonneg hy.1]; linarith [hy.2])).1.1
  have sum := P.near_sum Y
  have Z0 : 0 ≤ summed s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) Y := by
    rw [← sum]; exact integral_nonneg Y0.le fun y _ => P.near_nonneg y
  have up1 : ∫ y in (0 : ℝ)..Y, way ν s y ≤ (1 + ε) * (2 * summed s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) Y) := by
    rw [← sum, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on Y0.le i1 ((near_i.const_mul 2).const_mul _) fun y hy => (pt y hy).up
  have lo1 : 2 * summed s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) Y ≤ (1 + ε) * ∫ y in (0 : ℝ)..Y, way ν s y := by
    rw [← sum, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on Y0.le (near_i.const_mul 2) (i1.const_mul _) fun y hy => (pt y hy).low
  have bound : ∀ y ∈ Icc Y √(2 - s - us), 0 ≤ way ν s y ∧ way ν s y ≤ 600 / Y ^ 5 := fun y hy =>
    way_far n0 n1 s0 s1 Y0 hy.1 ((pow_le_pow_left₀ (Y0.le.trans hy.1) hy.2 2).trans (by rw [Rs]; linarith))
  have lo2 : 0 ≤ ∫ y in Y..√(2 - s - us), way ν s y := integral_nonneg YR fun y hy => (bound y hy).1
  have up2 : ∫ y in Y..√(2 - s - us), way ν s y ≤ 1200 / Y ^ 5 := by
    refine (integral_mono_on YR i2 intervalIntegrable_const fun y hy => (bound y hy).2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc (√(2 - s - us) - Y) * (600 / Y ^ 5) ≤ 2 * (600 / Y ^ 5) := by gcongr; linarith
      _ = _ := by ring
  have W1 := P.summed_le Y
  have W2 := P.whole_le Y0
  have Yy : 2 / Y ^ 2 ≤ 2 / Y ^ 5 := div_le_div_of_nonneg_left two_pos.le (by positivity) (pow_le_pow_of_le_one Y0.le Y1 (by norm_num))
  rw [leg_way n0 n1 s0 s1 us, ← integral_add_adjacent_intervals i1 i2]
  have l0 : 0 < lack ν := B.c_pos_f_pos (by linarith)
  have L0 : 0 < log (1 + √3 * lack ν / (side ν s - edge ν)) := C.c_pos_f_pos (by linarith)
  have W0 : 0 < whole s (kk ν) (dd ν s) := by
    have := C.g_pos
    exact pos_of_mul_pos_right this (by positivity)
  generalize log (1 + √3 * lack ν / (side ν s - edge ν)) = L at *
  generalize whole s (kk ν) (dd ν s) = W at *
  generalize summed s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) Y = Z at *
  generalize ∫ y in (0 : ℝ)..Y, way ν s y = I at *
  generalize ∫ y in Y..√(2 - s - us), way ν s y = J at *
  generalize lack ν = κ at *
  generalize kk ν = k at *
  have cube : (1 + ε) ^ 3 ≤ 1 + 7 * ε := by
    nlinarith [pow_pos ε0 2, pow_pos ε0 3, mul_nonneg ε0.le (by linarith : 0 ≤ 1 - ε), mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
  obtain ⟨V, hV⟩ : ∃ V, V = 1 / Y ^ 5 := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  rw [show 2400 / Y ^ 5 = 2400 * V by rw [hV]; ring]
  rw [show 1200 / Y ^ 5 = 1200 * V by rw [hV]; ring] at up2
  have W3 : W ≤ Z + 2 * V := by rw [hV]; refine W2.trans ?_; rw [mul_one_div]; linarith
  have E0 : 0 < 1 + ε := by linarith
  have I0 : 0 ≤ I := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2 * Z).trans lo1) E0
  have up : 2 * κ * (I + J) ≤ (1 + 7 * ε) * L + 2400 * V * κ := by
    have h1 : I ≤ (1 + ε) * (2 * W) := up1.trans (by gcongr)
    have h2 : κ * I ≤ ((1 + ε) * (k / 2)) * ((1 + ε) * (2 * W)) := mul_le_mul B.up h1 I0 (by positivity)
    have h3 : (1 + ε) ^ 2 * (2 * k * W) ≤ (1 + ε) ^ 2 * ((1 + ε) * L) := mul_le_mul_of_nonneg_left C.low (by positivity)
    have h4 : (1 + ε) ^ 3 * L ≤ (1 + 7 * ε) * L := by gcongr
    have h5 : κ * J ≤ κ * (1200 * V) := by gcongr
    nlinarith
  have lo : L ≤ (1 + 7 * ε) * (2 * κ * (I + J)) + 2400 * V * κ := by
    have h1 : L ≤ (1 + ε) * (2 * k * W) := C.up
    have h2 : k * W ≤ 2 * ((1 + ε) * κ) * (Z + 2 * V) := mul_le_mul (by linarith [B.low]) W3 W0.le (by positivity)
    have h3 : (1 + ε) ^ 2 * κ * (2 * Z) ≤ (1 + ε) ^ 2 * κ * ((1 + ε) * I) := by gcongr
    have h4 : (1 + ε) ^ 3 * (κ * I) ≤ (1 + 7 * ε) * (κ * I) := by gcongr
    have h5 : (1 + ε) ^ 2 * (κ * V) ≤ 4 * (κ * V) := by gcongr; nlinarith
    have h6 : 0 ≤ (1 + 7 * ε) * (κ * J) := by positivity
    have h7 : (1 + ε) * (k * W) ≤ (1 + ε) * (2 * ((1 + ε) * κ) * (Z + 2 * V)) := by gcongr
    have h8 : 0 < κ * V := by positivity
    nlinarith
  generalize 2 * κ * (I + J) = X at *
  have e7 : 7 * ε * L ≤ η * L := by gcongr
  have K0 : 0 ≤ 2400 * V * κ := by positivity
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rcases le_total L X with x | x
  · have : 0 ≤ η * L := by positivity
    linarith
  · have : 7 * ε * X ≤ 7 * ε * L := by gcongr
    linarith

/-- The law between the two laws, for all of a way: `us` and `ue` stand for where light sets out and where it is seen, by 1 over how far out that is, and
`2 - s` for where it turns back. -/
theorem one_law {us ue η : ℝ} (hs : 0 ≤ us) (hs2 : us < 2) (he : 0 ≤ ue) (he2 : ue < 2) (hη : 0 < η) : ∃ h K, 0 < h ∧ h ≤ 1 / 10 ∧ 0 ≤ K ∧
    ∀ ν s, 0 < ν → ν < s → s < h → 0 < lack ν ∧ 0 < passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) ∧
      |lack ν * (round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s)) -
          log (1 + √3 * lack ν / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν)))| ≤
        η * log (1 + √3 * lack ν / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))) + K * lack ν := by
  obtain ⟨h₁, K₁, a1, b1, c1, H₁⟩ := half_law hs hs2 hη
  obtain ⟨h₂, K₂, a2, b2, c2, H₂⟩ := half_law he he2 hη
  refine ⟨min h₁ h₂, (K₁ + K₂) / 2, lt_min a1 a2, (min_le_left _ _).trans b1, by positivity, fun ν s n0 s0 sh => ?_⟩
  obtain ⟨p, u⟩ := H₁ ν s n0 s0 (sh.trans_le (min_le_left _ _))
  obtain ⟨_, v⟩ := H₂ ν s n0 s0 (sh.trans_le (min_le_right _ _))
  have n1 : ν < 1 / 10 := s0.trans (sh.trans_le ((min_le_left _ _).trans b1))
  have e : passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) = side ν s - edge ν := by rw [edge_is n0 n1]; unfold side; ring
  rw [e]
  refine ⟨sqrt_pos.mpr (lack_small n0 n1).2, p, ?_⟩
  obtain ⟨u1, u2⟩ := abs_le.mp u
  obtain ⟨v1, v2⟩ := abs_le.mp v
  rw [abs_le]
  constructor <;> linarith

theorem grown {a b e B : ℝ} (a0 : 0 ≤ a) (aB : a ≤ B) (e0 : 0 ≤ e) (e1 : e ≤ 1) (h : b ≤ (1 + e) * a) :
    exp b - 1 ≤ (1 + e * exp (2 * B)) * (exp a - 1) := by
  have h1 : exp b ≤ exp a * exp (e * a) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have h2 : exp (e * a) ≤ 1 + e * a * exp (e * a) := by
    have h3 := add_one_le_exp (-(e * a))
    have h4 : exp (-(e * a)) * exp (e * a) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    nlinarith [exp_pos (e * a)]
  have h5 : exp a * exp (e * a) ≤ exp (2 * B) := by rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)
  have h6 : a ≤ exp a - 1 := by linarith [add_one_le_exp a]
  have h7 : exp a * exp (e * a) ≤ exp a * (1 + e * a * exp (e * a)) := mul_le_mul_of_nonneg_left h2 (exp_pos a).le
  have h8 : e * a * (exp a * exp (e * a)) ≤ e * a * exp (2 * B) := by gcongr
  have h9 : e * exp (2 * B) * a ≤ e * exp (2 * B) * (exp a - 1) := by gcongr
  nlinarith

/-- Where each ring is: light that turns by `T` in all passes `√3 κ / (e ^ (κ T) - 1)` outside of the edge of the dark, to within any part `η` of that, for
every hole near enough to the fastest and every ring from some number on, as far in as `κ T` is at most `B`. Neither how near nor which number hangs on the
ring. -/
theorem every_ring {us ue η B : ℝ} (hs : 0 ≤ us) (hs2 : us < 2) (he : 0 ≤ ue) (he2 : ue < 2) (hη : 0 < η) (hB : 0 < B) : ∃ h Θ, 0 < h ∧ 0 < Θ ∧
    ∀ ν s, 0 < ν → ν < s → s < h → Θ ≤ round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s) →
      lack ν * (round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s)) ≤ B →
      |(passing (hole ν) (2 - s) - passing (hole ν) (2 - ν)) /
          (√3 * lack ν / (exp (lack ν * (round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s))) - 1)) - 1| ≤ η := by
  obtain ⟨M, hM⟩ : ∃ M, M = exp (2 * (2 * B)) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact exp_pos _
  obtain ⟨ε, ε0, ε1, εη⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 4 ∧ 4 * ε * M ≤ η := by
    refine ⟨min (1 / 4) (η / (4 * M)), by positivity, min_le_left _ _, ?_⟩
    calc 4 * min (1 / 4) (η / (4 * M)) * M ≤ 4 * (η / (4 * M)) * M := by gcongr; exact min_le_right _ _
      _ = η := by field_simp
  obtain ⟨h, K, h0, _, K0, H⟩ := one_law hs hs2 he he2 ε0
  refine ⟨h, K / ε + 1, h0, by positivity, fun ν s n0 s0 sh hT hTB => ?_⟩
  obtain ⟨l0, b0, law⟩ := H ν s n0 s0 sh
  generalize round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s) = T at *
  generalize passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) = β at *
  generalize lack ν = κ at *
  have r3 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have u0 : 0 < √3 * κ / β := by positivity
  have L0 : 0 < log (1 + √3 * κ / β) := log_pos (by linarith)
  have eL : exp (log (1 + √3 * κ / β)) - 1 = √3 * κ / β := by rw [exp_log (by linarith)]; ring
  have KT : K ≤ ε * T := by
    have : K / ε ≤ T := by linarith
    rw [div_le_iff₀ ε0] at this
    linarith
  have KT' : K * κ ≤ ε * (κ * T) := by
    calc K * κ ≤ ε * T * κ := by gcongr
      _ = _ := by ring
  generalize hL : log (1 + √3 * κ / β) = L at *
  generalize κ * T = t at *
  obtain ⟨l1, l2⟩ := abs_le.mp law
  have t0 : 0 < t := by nlinarith
  have tL : t ≤ (1 + 4 * ε) * L := by
    have : (1 - ε) * t ≤ (1 - ε) * ((1 + 4 * ε) * L) := by
      nlinarith [mul_nonneg (mul_nonneg ε0.le (by linarith : 0 ≤ 1 / 4 - ε)) L0.le, mul_pos ε0 L0]
    exact le_of_mul_le_mul_left this (by linarith)
  have Lt : L ≤ (1 + 4 * ε) * t := by
    have : (1 - ε) * L ≤ (1 - ε) * ((1 + 4 * ε) * t) := by
      nlinarith [mul_nonneg (mul_nonneg ε0.le (by linarith : 0 ≤ 1 / 4 - ε)) t0.le, mul_pos ε0 t0]
    exact le_of_mul_le_mul_left this (by linarith)
  have LB : L ≤ 2 * B := by nlinarith
  have g1 := grown L0.le LB (by positivity) (by linarith) tL
  have g2 := grown t0.le (by linarith : t ≤ 2 * B) (by positivity) (by linarith) Lt
  rw [← hM, eL] at g1 g2
  have x0 : 0 < exp t - 1 := by linarith [add_one_le_exp t]
  have e : β / (√3 * κ / (exp t - 1)) = (exp t - 1) / (√3 * κ / β) := by field_simp
  rw [e]
  generalize √3 * κ / β = u at *
  generalize exp t - 1 = x at *
  have q1 : 4 * ε * M * u ≤ η * u := by gcongr
  rw [show x / u - 1 = (x - u) / u by field_simp, abs_div, abs_of_pos u0, div_le_iff₀ u0, abs_le]
  refine ⟨?_, by linarith⟩
  rcases le_total u x with y | y
  · have : 0 ≤ η * u := by positivity
    linarith
  · have : 4 * ε * M * x ≤ 4 * ε * M * u := by gcongr
    linarith

/-- Light that passes at the edge of the dark can only just go round, at `2 - ν`: there it neither comes nearer nor goes, and does not begin to. -/
theorem edge_circles {ν : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10) (u : ℝ) :
    depth (hole ν) (passing (hole ν) (2 - ν)) u = (1 - u / (2 - ν)) ^ 2 * (1 + 2 * (u / (2 - ν))) := by
  have c : 0 < 2 - ν := by linarith
  have e : edge ν ^ 2 = 2 / (2 - ν) ^ 3 := by rw [eq_div_iff (by positivity)]; exact edge_sq n0 n1
  have h : (hole ν) ^ 2 - (hole ν + edge ν) ^ 2 = -(3 / (2 - ν) ^ 2) := by
    have : (hole ν) ^ 2 - (hole ν + edge ν) ^ 2 = -(edge ν ^ 2 * (3 / 2 * (2 - ν))) := by rw [hole_edge n0 n1]; ring
    rw [this, e]
    field_simp
  unfold depth
  rw [edge_is n0 n1, h, add_sub_cancel_left, e]
  field_simp
  ring

/-- Light that turns back at `2 - s` has nothing left of its coming nearer there. -/
theorem turns_back {ν s : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10) (s0 : ν < s) (s1 : s < 1 / 10) :
    depth (hole ν) (passing (hole ν) (2 - s)) (2 - s) = 0 := by
  have b : passing (hole ν) (2 - s) = hole ν + side ν s := by unfold side; ring
  unfold depth
  rw [b]
  linear_combination -side_quad n0 n1 s0 s1

/-- Every hole that turns faster than one of these is one of these. -/
theorem faster_hole {ν₁ κ : ℝ} (h0 : 0 < ν₁) (h1 : ν₁ < 1 / 10) (k0 : 0 < κ) (k1 : κ < lack ν₁) :
    ∃ ν, 0 < ν ∧ ν < ν₁ ∧ lack ν = κ ∧ hole ν = √(1 - κ ^ 2) / 2 := by
  have r4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have z : lack 0 = 0 := by
    unfold lack hole turning
    rw [mul_zero, sub_zero, r4]
    norm_num
  have turns : ContinuousOn hole (Icc 0 ν₁) := fun ν hν => by
    have p : 0 < √(4 - 2 * ν) := sqrt_pos.mpr (by linarith [hν.2])
    have h := over_at (f := fun ν : ℝ => 3 * √(4 - 2 * ν) ^ 2 - 4) (g := fun ν : ℝ => 2 * √(4 - 2 * ν) ^ 3) (x := ν) (by fun_prop) (by fun_prop)
      (mul_pos two_pos (pow_pos p 3)).ne'
    unfold hole turning
    exact h.continuousWithinAt
  have con : ContinuousOn lack (Icc 0 ν₁) := by
    unfold lack
    exact (continuousOn_const.sub ((turns.pow 2).const_mul 4)).sqrt
  obtain ⟨ν, ⟨a, b⟩, e⟩ := intermediate_value_Ioo h0.le con ⟨by rw [z]; exact k0, k1⟩
  have b1 := b.trans h1
  refine ⟨ν, a, b, e, ?_⟩
  have sq : κ ^ 2 = 1 - 4 * hole ν ^ 2 := by rw [← e]; exact sq_sqrt (lack_small a b1).2.le
  rw [sq, show 1 - (1 - 4 * hole ν ^ 2) = (2 * hole ν) ^ 2 by ring, sqrt_sq (by linarith [hole_pos a b1])]
  ring

/-- Every hole near enough to the fastest is one of these. -/
theorem every_hole {ν₁ : ℝ} (h0 : 0 < ν₁) (h1 : ν₁ < 1 / 10) : ∃ κ₀, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ < κ₀ →
    ∃ ν, 0 < ν ∧ ν < ν₁ ∧ lack ν = κ ∧ hole ν = √(1 - κ ^ 2) / 2 :=
  ⟨lack ν₁, sqrt_pos.mpr (lack_small h0 h1).2, fun _ => faster_hole h0 h1⟩

/-- The law as the papers have it, with the weight of the hole as 1. The hole turns with `a = √(1 - κ²)`. Light sets out from `rs` and is seen at `ro`, both
outside of the horizon of the fastest, and passes at `b`; `bc` is the edge of the dark, for the light that can only just go round, at `rc`. `T` is the
angle that light turns by in all. So near the hole two kinds of light turn back at the same `r₀`; `passing` says which one is meant, the one whose angle `T` is. -/
theorem as_in_the_papers {rs ro η B : ℝ} (hs : 1 < rs) (ho : 1 < ro) (hη : 0 < η) (hB : 0 < B) :
    ∃ κ₀ Θ h, 0 < κ₀ ∧ 0 < Θ ∧ 0 < h ∧ ∀ κ, 0 < κ → κ < κ₀ → ∃ rc bc, 1 < rc ∧ rc < 1 + h ∧
      (∀ r, 0 < r → depth (√(1 - κ ^ 2) / 2) (bc / 2) (2 / r) = (1 - rc / r) ^ 2 * (1 + 2 * (rc / r))) ∧
      ∀ r₀, rc < r₀ → r₀ < 1 + h → ∃ b, bc < b ∧ b = 2 * passing (√(1 - κ ^ 2) / 2) (2 / r₀) ∧ depth (√(1 - κ ^ 2) / 2) (b / 2) (2 / r₀) = 0 ∧
        ∀ T, T = round_leg (√(1 - κ ^ 2) / 2) (2 / rs) (2 / r₀) + round_leg (√(1 - κ ^ 2) / 2) (2 / ro) (2 / r₀) → Θ ≤ T → κ * T ≤ B →
          |(b - bc) / (2 * √3 * κ / (exp (κ * T) - 1)) - 1| ≤ η := by
  have us : ∀ r : ℝ, 1 < r → 0 ≤ 2 / r ∧ 2 / r < 2 := fun r hr => ⟨by positivity, by rw [div_lt_iff₀ (by linarith)]; linarith⟩
  obtain ⟨h₁, Θ, a1, Θ0, H⟩ := every_ring (us rs hs).1 (us rs hs).2 (us ro ho).1 (us ro ho).2 hη hB
  obtain ⟨h₂, _, a2, b2, _, G⟩ := one_law (us rs hs).1 (us rs hs).2 (us ro ho).1 (us ro ho).2 one_pos
  obtain ⟨h, h0, l1, l2⟩ : ∃ h, 0 < h ∧ h ≤ h₁ ∧ h ≤ h₂ := ⟨min h₁ h₂, lt_min a1 a2, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ₀, k0, K⟩ := every_hole (ν₁ := h / 2) (by linarith) (by linarith)
  refine ⟨κ₀, Θ, h / 2, k0, Θ0, by linarith, fun κ c0 c1 => ?_⟩
  obtain ⟨ν, n0, nh, lk, hk⟩ := K κ c0 c1
  have n1 : ν < 1 / 10 := by linarith
  have c : 0 < 2 - ν := by linarith
  refine ⟨2 / (2 - ν), 2 * passing (hole ν) (2 - ν), by rw [lt_div_iff₀ c]; linarith, by rw [div_lt_iff₀ c]; linarith [mul_lt_mul_of_pos_left n1 h0], fun r r0 => ?_, fun r₀ g1 g2 => ?_⟩
  · rw [← hk, mul_div_cancel_left₀ _ two_ne_zero, edge_circles n0 n1]
    congr 2
    · congr 1; field_simp
    · congr 1; field_simp
  · have r1 : 0 < r₀ := (by positivity : 0 < 2 / (2 - ν)).trans g1
    obtain ⟨s, hs'⟩ : ∃ s, s = 2 - 2 / r₀ := ⟨_, rfl⟩
    have e : 2 / r₀ = 2 - s := by rw [hs']; ring
    have s0 : ν < s := by
      rw [div_lt_iff₀ c] at g1
      have : 2 / r₀ < 2 - ν := by rw [div_lt_iff₀ r1]; linarith
      linarith
    have sh : s < h := by
      have : 2 - h < 2 / r₀ := by rw [lt_div_iff₀ r1]; nlinarith
      linarith
    obtain ⟨_, p, _⟩ := G ν s n0 s0 (sh.trans_le l2)
    refine ⟨2 * passing (hole ν) (2 - s), by linarith, by rw [← hk, e], ?_, fun T hT t1 t2 => ?_⟩
    · rw [← hk, e, mul_div_cancel_left₀ _ two_ne_zero]
      exact turns_back n0 n1 s0 (by linarith)
    · rw [← hk, e] at hT
      have := H ν s n0 s0 (sh.trans_le l1) (by rw [← hT]; exact t1) (by rw [← hT, lk]; exact t2)
      rw [← hT, lk] at this
      convert this using 3
      rw [show 2 * passing (hole ν) (2 - s) - 2 * passing (hole ν) (2 - ν) = 2 * (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))
          by ring,
        show 2 * √3 * κ / (exp (κ * T) - 1) = 2 * (√3 * κ / (exp (κ * T) - 1)) by ring, mul_div_mul_left _ _ two_ne_zero]

end BlackHole.Between
