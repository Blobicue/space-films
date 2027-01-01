import Pair.Formulas

/-!
How two that go round each other come closer, as long as they are slow: each round takes away as much energy as the waves carry, by Einstein's formula of 1918 as Peters
had it in 1964. Taken for granted are that formula, Newton's for the energy, and that they go on circles. Near the end none of these is true, and the program goes
by more terms and then by something else.
-/

namespace Pair

open Real Set

/-- What the waves take is how they come closer. -/
theorem closes {ν : ℝ} {r : ℝ → ℝ} {t r' : ℝ} (hν : 0 < ν) (h0 : 0 < r t) (hr : HasDerivAt r r' t)
    (given : HasDerivAt (fun s => -(ν / (2 * r s))) (-(32 / 5 * ν ^ 2 / r t ^ 5)) t) : r' = closing ν (r t) := by
  have d : HasDerivAt (fun s => -(ν / (2 * r s))) (ν * r' / (2 * r t ^ 2)) t := by
    have := ((hr.const_mul 2).fun_inv (by positivity)).const_mul ν
    refine (this.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [div_eq_mul_inv])).congr_deriv ?_
    field_simp
  have e := d.unique given
  unfold closing
  field_simp at e ⊢
  linarith

/-- However they came there: the fourth power of how far apart they are falls evenly, and so it is over at the latest after `lasts`. -/
theorem time_left {ν T : ℝ} {r : ℝ → ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (h0 : ∀ t ∈ Icc 0 T, 0 < r t) (hr : ∀ t ∈ Icc 0 T, HasDerivAt r (closing ν (r t)) t) :
    (∀ t ∈ Icc 0 T, r t ^ 4 = r 0 ^ 4 - 256 / 5 * ν * t) ∧ T < lasts ν (r 0) := by
  have d : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => r s ^ 4 + 256 / 5 * ν * s) 0 t := by
    intro t ht
    have p := h0 t ht
    have c : r t ^ 3 * (64 / 5 * ν / r t ^ 3) = 64 / 5 * ν := by field_simp
    have e : (4 : ℝ) * r t ^ 3 * closing ν (r t) + 256 / 5 * ν * 1 = 0 := by
      unfold closing
      linear_combination (-4) * c
    refine (((hr t ht).fun_pow 4).fun_add ((hasDerivAt_id' t).const_mul (256 / 5 * ν))).congr_deriv ?_
    push_cast
    exact e
  have all : ∀ t ∈ Icc 0 T, r t ^ 4 = r 0 ^ 4 - 256 / 5 * ν * t := by
    intro t ht
    have := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
    simp only [mul_zero, add_zero] at this
    linarith
  refine ⟨all, ?_⟩
  have e := all T (right_mem_Icc.mpr hT)
  have p : 0 < r T ^ 4 := pow_pos (h0 T (right_mem_Icc.mpr hT)) 4
  unfold lasts
  rw [lt_div_iff₀ hν]
  linarith

/-- And there is such a way, which lasts just as long. -/
theorem there_is {ν r₀ t : ℝ} (hν : 0 < ν) (h0 : 0 < r₀) (ht : t < lasts ν r₀) :
    HasDerivAt (fun s => √√(r₀ ^ 4 - 256 / 5 * ν * s)) (closing ν (√√(r₀ ^ 4 - 256 / 5 * ν * t))) t ∧ √√(r₀ ^ 4 - 256 / 5 * ν * 0) = r₀
      ∧ √√(r₀ ^ 4 - 256 / 5 * ν * lasts ν r₀) = 0 := by
  have u0 : 0 < r₀ ^ 4 - 256 / 5 * ν * t := by
    unfold lasts at ht
    rw [lt_div_iff₀ hν] at ht
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have s0 : 0 < √(r₀ ^ 4 - 256 / 5 * ν * t) := sqrt_pos.mpr u0
    have q0 : 0 < √√(r₀ ^ 4 - 256 / 5 * ν * t) := sqrt_pos.mpr s0
    have q2 : √√(r₀ ^ 4 - 256 / 5 * ν * t) ^ 2 = √(r₀ ^ 4 - 256 / 5 * ν * t) := sq_sqrt s0.le
    have d : HasDerivAt (fun s => r₀ ^ 4 - 256 / 5 * ν * s) (-(256 / 5 * ν)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (256 / 5 * ν)).const_sub (r₀ ^ 4)
    refine ((d.sqrt u0.ne').sqrt s0.ne').congr_deriv ?_
    unfold closing
    rw [← q2]
    have : √(√√(r₀ ^ 4 - 256 / 5 * ν * t) ^ 2) = √√(r₀ ^ 4 - 256 / 5 * ν * t) := sqrt_sq q0.le
    rw [this]
    field_simp
    norm_num
  · rw [mul_zero, sub_zero, show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, sqrt_sq (by positivity), sqrt_sq h0.le]
  · have : r₀ ^ 4 - 256 / 5 * ν * lasts ν r₀ = 0 := by
      unfold lasts
      field_simp
      ring
    rw [this, sqrt_zero, sqrt_zero]

/-- They go round faster and faster: so the waves are heard higher and higher. -/
theorem rises {ν : ℝ} {r : ℝ → ℝ} {t : ℝ} (hν : 0 < ν) (h0 : 0 < r t) (hr : HasDerivAt r (closing ν (r t)) t) :
    HasDerivAt (fun s => pace (r s)) (96 / 5 * ν / (r t ^ 5 * √(r t))) t ∧ 0 < 96 / 5 * ν / (r t ^ 5 * √(r t)) := by
  have q0 : 0 < √(r t) := sqrt_pos.mpr h0
  have q2 : √(r t) ^ 2 = r t := sq_sqrt h0.le
  refine ⟨?_, by positivity⟩
  have d := (hr.fun_mul (hr.sqrt h0.ne')).fun_inv (by positivity : r t * √(r t) ≠ 0)
  refine (d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [pace])).congr_deriv ?_
  unfold closing
  generalize √(r t) = q at *
  rw [← q2]
  field_simp
  ring

/-- How far round they come meanwhile: what is left of it is `r² √r / (32 ν)`. -/
theorem angle_left {ν T : ℝ} {r φ : ℝ → ℝ} (hν : 0 < ν) (h0 : ∀ t ∈ Icc 0 T, 0 < r t) (hr : ∀ t ∈ Icc 0 T, HasDerivAt r (closing ν (r t)) t)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (pace (r t)) t) :
    ∀ t ∈ Icc 0 T, φ t - φ 0 = (r 0 ^ 2 * √(r 0) - r t ^ 2 * √(r t)) / (32 * ν) := by
  have d : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => φ s + r s ^ 2 * √(r s) / (32 * ν)) 0 t := by
    intro t ht
    have p := h0 t ht
    have q0 : 0 < √(r t) := sqrt_pos.mpr p
    have q2 : √(r t) ^ 2 = r t := sq_sqrt p.le
    refine ((hφ t ht).fun_add ((((hr t ht).fun_pow 2).fun_mul ((hr t ht).sqrt p.ne')).div_const (32 * ν))).congr_deriv ?_
    unfold closing pace
    generalize √(r t) = q at *
    rw [← q2]
    field_simp
    norm_num
    ring
  intro t ht
  have := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  beta_reduce at this
  rw [sub_div]
  linarith

/-- The waves tell only one mass of the two: how fast the tone rises at a given tone goes by `m₁ m₂ / (m₁ + m₂) ^ (1/3)`, which is the
`5/3`th power of what is called the chirp mass. -/
theorem one_mass {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    m * n / (m + n) ^ 2 * (m + n) ^ (5 / 3 : ℝ) = ((m * n) ^ (3 / 5 : ℝ) / (m + n) ^ (1 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  have s : 0 < m + n := by positivity
  have p : 0 < m * n := by positivity
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul p.le, ← rpow_mul s.le]
  norm_num
  rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv (m * n)]
  congr 1
  rw [← rpow_natCast, ← rpow_sub s, ← rpow_neg s.le]
  norm_num

/-- After half a round they stand as before, as the waves do not tell which is which: so there are two swings of them for each round. -/
theorem twice (r θ : ℝ) : (r * cos θ) ^ 2 = r ^ 2 / 2 + r ^ 2 / 2 * cos (2 * θ) := by
  rw [cos_two_mul]
  ring

end Pair
