import BlackHole.Formulas

/-! How light goes, and what is seen of it. -/

namespace BlackHole

/-- Along a way of light, that follows `u'' = 3/2 u² - u`, one number stays the same: how far aside it would pass. -/
theorem light_keeps (u v : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (3 / 2 * u t ^ 2 - u t) t) (s t : ℝ) :
    v s ^ 2 + bend (u s) = v t ^ 2 + bend (u t) := by
  have h : ∀ x, HasDerivAt (fun x => v x ^ 2 + (u x ^ 2 - u x ^ 3)) 0 x := by
    intro x
    have h2 := ((hv x).pow 2).add (((hu x).pow 2).sub ((hu x).pow 3))
    refine (h2.congr_deriv ?_)
    push_cast
    ring
  have h3 := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t
  simpa [bend] using h3

theorem bend_gap (u : ℝ) : 4 / 27 - bend u = (u - 2 / 3) ^ 2 * (u + 1 / 3) := by
  unfold bend; ring

/-- Nothing bends light more than what it meets at 1.5 radii. -/
theorem bend_le {u : ℝ} (hu : 0 ≤ u) : bend u ≤ 4 / 27 := by
  have h := mul_nonneg (sq_nonneg (u - 2 / 3)) (by linarith : 0 ≤ u + 1 / 3)
  linarith [bend_gap u]

theorem bend_eq_iff {u : ℝ} (hu : 0 ≤ u) : bend u = 4 / 27 ↔ u = 2 / 3 := by
  constructor
  · intro h
    have h0 : (u - 2 / 3) ^ 2 * (u + 1 / 3) = 0 := by rw [← bend_gap, h]; ring
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
    · linarith
  · rintro rfl
    norm_num [bend]

/-- The one circle that light can go round on is at 1.5 radii. -/
theorem light_circle {u : ℝ} (hu : 0 < u) : 3 / 2 * u ^ 2 - u = 0 ↔ u = 2 / 3 := by
  constructor
  · intro h
    have h0 : u * (3 / 2 * u - 1) = 0 := by linarith [h, (by ring : u * (3 / 2 * u - 1) = 3 / 2 * u ^ 2 - u)]
    rcases mul_eq_zero.mp h0 with h1 | h1 <;> linarith
  · rintro rfl
    norm_num

/-- Light that would pass nearer than the root of 27/4 never turns round: whatever way it goes, in or out, it goes on. -/
theorem no_way_back {u v q : ℝ} (hu : 0 ≤ u) (hq : 4 / 27 < q) (h : v ^ 2 + bend u = q) : v ≠ 0 := by
  rintro rfl
  have := bend_le hu
  norm_num at h
  linarith

/-- The edge of the shadow is where light looks that passes just at the root of 27/4: one who stands at `r` sees light that
would pass at `b` so far aside of the middle that the square of the sine is `b² slow r / r²`. -/
theorem shadow_edge {r b : ℝ} (hr : 1 < r) :
    b ^ 2 * slow r / r ^ 2 = shadow r ↔ b ^ 2 = 27 / 4 := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < slow r / r ^ 2 := by
    unfold slow
    have : 1 / r < 1 := (div_lt_one h0).mpr hr
    have : 0 < 1 - 1 / r := by linarith
    positivity
  unfold shadow
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_left_inj' h1.ne'

theorem shadow_bend {r : ℝ} (hr : r ≠ 0) : shadow r = 27 / 4 * bend (1 / r) := by
  unfold shadow slow bend
  field_simp

/-- There is always such a place to look: the sine is never more than 1. -/
theorem shadow_le_one {r : ℝ} (hr : 0 < r) : shadow r ≤ 1 := by
  rw [shadow_bend hr.ne']
  linarith [bend_le (one_div_pos.mpr hr).le]

/-- Only at 1.5 radii is the shadow just half of all there is to see. -/
theorem shadow_half {r : ℝ} (hr : 0 < r) : shadow r = 1 ↔ r = 3 / 2 := by
  rw [shadow_bend hr.ne']
  have h := bend_eq_iff (one_div_pos.mpr hr).le
  constructor
  · intro h1
    have h2 := h.mp (by linarith)
    field_simp at h2
    linarith
  · rintro rfl
    norm_num [bend]

/-- Nearer than 1.5 radii light that sets out level, neither in nor out, falls in, so that the shadow is more than half of
all there is to see; and further out it gets away, and it is less. This is which of the two angles with that sine it is. -/
theorem level_light {r : ℝ} (hr : 0 < r) :
    (0 < 3 / 2 * (1 / r) ^ 2 - 1 / r ↔ r < 3 / 2) ∧ (3 / 2 * (1 / r) ^ 2 - 1 / r < 0 ↔ 3 / 2 < r) := by
  have h : 3 / 2 * (1 / r) ^ 2 - 1 / r = (3 / 2 - r) / r ^ 2 := by field_simp
  have h2 : 0 < r ^ 2 := by positivity
  rw [h]
  constructor
  · rw [div_pos_iff_of_pos_right h2]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ h2, zero_mul]; constructor <;> intro h <;> linarith

end BlackHole
