import BlackHole.Last

/-!
How long the fall lasts for one who keeps an energy of `e`, which is what an engine changes. Only falling, one goes in at the root of
`e² - 1 + 1/r`, so that what is left is a sum of `1 / √(1/r - (1 - e²))`. Here are the formulas that the program has for it (`Hole::lasts` in
`scene/src/hole.rs`), one for `e² < 1`, one for `e² > 1`, one for `e² = 1`, and that inside of the horizon less is left the further `e` is from 0
(`struggle`). So a push that takes energy away helps as long as there is some, and past 0 each push costs time.
-/

namespace BlackHole

open Real Set

/-- What is left at `r`, with `k` for `1 - e²`. -/
noncomputable def remains (k r : ℝ) : ℝ :=
  if 0 < k then left (k * r) / (k * √k)
  else if k < 0 then (√(-k * r) * √(1 + -k * r) - arsinh (√(-k * r))) / (-k * √(-k))
  else 2 / 3 * (r * √r)

theorem remains_zero (k : ℝ) : remains k 0 = 0 := by
  unfold remains
  split_ifs <;> simp [left_zero]

theorem remains_continuous (k : ℝ) : Continuous (remains k) := by
  unfold remains
  split_ifs
  · exact (left_continuous.comp (continuous_const.mul continuous_id)).div_const _
  · exact (((by fun_prop : Continuous fun r : ℝ => √(-k * r) * √(1 + -k * r))).sub
      (continuous_arsinh.comp (by fun_prop))).div_const _
  · fun_prop

/-- One who only outruns light needs so long for each part of the way. -/
theorem remains_deriv {k r : ℝ} (h0 : 0 < r) (h1 : k * r < 1) : HasDerivAt (remains k) (1 / √(1 / r - k)) r := by
  have r0 : 0 < √r := sqrt_pos.mpr h0
  have r2 : √r ^ 2 = r := sq_sqrt h0.le
  rcases lt_trichotomy k 0 with hk | hk | hk
  · obtain ⟨m, hm⟩ : ∃ m, m = -k := ⟨_, rfl⟩
    have m0 : 0 < m := by linarith
    have e : remains k = fun r => (√(m * r) * √(1 + m * r) - arsinh (√(m * r))) / (m * √m) := by
      funext x
      unfold remains
      simp only [not_lt.mpr hk.le, hk, ite_true, ite_false, ← hm]
    have p : 0 < m * r := mul_pos m0 h0
    have a : 0 < √(m * r) := sqrt_pos.mpr p
    have b : 0 < √(1 + m * r) := sqrt_pos.mpr (by linarith)
    have a2 : √(m * r) ^ 2 = m * r := sq_sqrt p.le
    have b2 : √(1 + m * r) ^ 2 = 1 + m * r := sq_sqrt (by linarith)
    have s0 : 0 < √m := sqrt_pos.mpr m0
    have dm : HasDerivAt (fun x : ℝ => m * x) m r := by simpa using (hasDerivAt_id' r).const_mul m
    have da : HasDerivAt (fun x : ℝ => √(m * x)) (m / (2 * √(m * r))) r := dm.sqrt p.ne'
    have db : HasDerivAt (fun x : ℝ => √(1 + m * x)) (m / (2 * √(1 + m * r))) r := (dm.const_add 1).sqrt (by linarith)
    have dc : HasDerivAt (fun x : ℝ => arsinh (√(m * x))) ((√(1 + √(m * r) ^ 2))⁻¹ * (m / (2 * √(m * r)))) r :=
      (hasDerivAt_arsinh _).comp r da
    have g : √(1 / r - k) = √m * √(1 + m * r) / √(m * r) := by
      rw [← sqrt_mul m0.le, ← sqrt_div (by positivity)]
      congr 1
      rw [show k = -m by linarith]
      field_simp
      ring
    rw [e, g]
    refine (((da.mul db).sub dc).div_const _).congr_deriv ?_
    rw [a2]
    field_simp
    rw [a2, b2]
    ring
  · have e : remains k = fun r => 2 / 3 * (r * √r) := by
      funext x
      unfold remains
      simp [hk]
    have g : √(1 / r - k) = 1 / √r := by rw [hk, sub_zero, sqrt_div zero_le_one, sqrt_one]
    rw [e, g]
    refine (((hasDerivAt_id' r).mul (hasDerivAt_sqrt h0.ne')).const_mul (2 / 3)).congr_deriv ?_
    field_simp
    rw [r2]
    ring
  · have e : remains k = fun r => left (k * r) / (k * √k) := by
      funext x
      unfold remains
      simp only [hk, ite_true]
    have s0 : 0 < √k := sqrt_pos.mpr hk
    have p : 0 < 1 / (k * r) - 1 := sub_pos.mpr ((one_lt_div (mul_pos hk h0)).mpr h1)
    have q : 0 < √(1 / (k * r) - 1) := sqrt_pos.mpr p
    have dm : HasDerivAt (fun x : ℝ => k * x) k r := by simpa using (hasDerivAt_id' r).const_mul k
    have g : √(1 / r - k) = √k * √(1 / (k * r) - 1) := by
      rw [← sqrt_mul hk.le]
      congr 1
      field_simp
    rw [e, g]
    refine (((left_deriv (mul_pos hk h0) h1).comp r dm).div_const _).congr_deriv ?_
    field_simp

/-- At the horizon the three are what the watch shows there: `π / 2` for no energy, and two thirds for who came from far away. -/
theorem remains_most : remains 1 1 = π / 2 := by simp [remains, left_one]

theorem remains_from_far : remains 0 1 = 2 / 3 := by simp [remains]

/-- Inside, the further what one keeps is from 0, one way or the other, the less time is left. -/
theorem struggle {e f r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (h : |e| < |f|) : remains (1 - f ^ 2) r < remains (1 - e ^ 2) r := by
  have sq : e ^ 2 < f ^ 2 := sq_lt_sq.mpr h
  have small : ∀ (g x : ℝ), 0 < x → x < 1 → (1 - g ^ 2) * x < 1 := by
    intro g x x0 x1
    have : 0 ≤ g ^ 2 * x := by positivity
    linarith
  have m : StrictMonoOn (fun x => remains (1 - e ^ 2) x - remains (1 - f ^ 2) x) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ((remains_continuous _).sub (remains_continuous _)).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have d : HasDerivAt (fun x => remains (1 - e ^ 2) x - remains (1 - f ^ 2) x) (1 / √(1 / x - (1 - e ^ 2)) - 1 / √(1 / x - (1 - f ^ 2))) x :=
      (remains_deriv hx.1 (small e x hx.1 hx.2)).sub (remains_deriv hx.1 (small f x hx.1 hx.2))
    rw [d.deriv]
    have a : 0 < 1 / x - (1 - e ^ 2) := by
      have : 0 < 1 / x - 1 := sub_pos.mpr ((one_lt_div hx.1).mpr hx.2)
      have := sq_nonneg e
      linarith
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (sqrt_pos.mpr a) (sqrt_lt_sqrt a.le (by linarith)))
  have := m (left_mem_Icc.mpr zero_le_one) ⟨h0.le, h1⟩ h0
  simp only [remains_zero, sub_zero] at this
  linarith

end BlackHole
