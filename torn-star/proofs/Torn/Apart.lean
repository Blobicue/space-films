import Torn.Formulas

/-!
How close is too close, and what becomes of each half.
-/

namespace Torn

open Real

/-- The near side of a star is pulled harder than its middle, by at least `2 M R / r³`. -/
theorem pulled {M R r : ℝ} (hM : 0 < M) (hR : 0 < R) (h : R < r) : 2 * M * R / r ^ 3 < M / (r - R) ^ 2 - M / r ^ 2 := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < r - R := by linarith
  have e : M / (r - R) ^ 2 - M / r ^ 2 - 2 * M * R / r ^ 3 = M * R ^ 2 * (3 * r - 2 * R) / (r ^ 3 * (r - R) ^ 2) := by
    field_simp
    ring
  have : 0 < M * R ^ 2 * (3 * r - 2 * R) / (r ^ 3 * (r - R) ^ 2) := by
    have : 0 < 3 * r - 2 * R := by linarith
    positivity
  linarith

/-- Nearer than this, the hole pulls the near side of a star away from its middle harder than the star holds it. `M` is the mass of the hole and `m` of the star. -/
theorem too_close {M m R r : ℝ} (hM : 0 < M) (hR : 0 < R) (h : R < r) (near : m * r ^ 3 ≤ 2 * M * R ^ 3) :
    m / R ^ 2 < M / (r - R) ^ 2 - M / r ^ 2 := by
  have h0 : 0 < r := by linarith
  refine lt_of_le_of_lt ?_ (pulled hM hR h)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc m * r ^ 3 ≤ 2 * M * R ^ 3 := near
    _ = 2 * M * R * R ^ 2 := by ring

/-- Whether a star is torn where it can be seen, or only within the hole: the place where it is torn, `r³ = R³ M / m`, is outside of the horizon, `2 M`,
just for holes that are light enough. The heavier a hole, the gentler it is at its edge. -/
theorem seen_to_be_torn {M m R r : ℝ} (hM : 0 < M) (hm : 0 < m) (hr : 0 < r) (torn : r ^ 3 = R ^ 3 * (M / m)) :
    2 * M < r ↔ 8 * M ^ 2 * m < R ^ 3 := by
  have e : r ^ 3 - (2 * M) ^ 3 = (R ^ 3 - 8 * M ^ 2 * m) * (M / m) := by
    rw [torn]
    field_simp
    ring
  have hq : 0 < M / m := by positivity
  constructor
  · intro h
    have : (2 * M) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have : 0 < (R ^ 3 - 8 * M ^ 2 * m) * (M / m) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mpr hq
    linarith
  · intro h
    have : 0 < (R ^ 3 - 8 * M ^ 2 * m) * (M / m) := mul_pos (by linarith) hq
    exact lt_of_pow_lt_pow_left₀ 3 hr.le (by linarith)

/-- The half that is nearer to the hole as the star comes apart stays with it, and the half that is further away is gone for good: each bit by itself. -/
theorem half_stays {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : x < r) : energy M r x < 0 ↔ 0 < x := by
  have h1 : 0 < r - x := by linarith
  have e : energy M r x = -(M * x) / (r * (r - x)) := by
    unfold energy
    field_simp
    ring
  rw [e, div_neg_iff]
  have : 0 < r * (r - x) := by positivity
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · have : 0 < M * x := by linarith
      exact (pos_iff_pos_of_mul_pos this).mp hM
  · intro h
    right
    exact ⟨by have := mul_pos hM h; linarith, this⟩

/-- How much the bits of one star come to differ: by `M x / r²` at the least, for what is nearer by `x`. -/
theorem spread {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : x < r) : energy M r x ≤ -(M * x / r ^ 2) := by
  have h1 : 0 < r - x := by linarith
  have e : -(M * x / r ^ 2) - energy M r x = M * x ^ 2 / (r ^ 2 * (r - x)) := by
    unfold energy
    field_simp
    ring
  have : 0 ≤ M * x ^ 2 / (r ^ 2 * (r - x)) := by positivity
  linarith

end Torn
