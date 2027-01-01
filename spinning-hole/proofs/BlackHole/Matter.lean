import BlackHole.Formulas

/-! How things fall and go round, and where nothing can stand any more. -/

namespace BlackHole

/-- One can stand still outside of the horizon, and nowhere else. -/
theorem stands_iff {r : ℝ} (hr : 0 < r) : 0 < slow r ↔ 1 < r := by
  unfold slow
  rw [sub_pos, div_lt_one hr]

/-- Along the way of a thing that falls, as `Hole::fall` follows it, its energy stays what it was. -/
theorem fall_keeps (h : ℝ) (r v : ℝ → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (h0 : ∀ t, r t ≠ 0)
    (hv : ∀ t, HasDerivAt v (h / r t ^ 3 - 1 / (2 * r t ^ 2) * (1 + 3 * h / r t ^ 2)) t) (s t : ℝ) :
    v s ^ 2 + holds h (r s) = v t ^ 2 + holds h (r t) := by
  have key : ∀ x, HasDerivAt (fun x => v x ^ 2 + (1 - (r x)⁻¹) * (1 + h * ((r x)⁻¹) ^ 2)) 0 x := by
    intro x
    have hi := (hr x).inv (h0 x)
    have h1 := (hi.const_sub 1).mul (((hi.pow 2).const_mul h).const_add 1)
    refine (((hv x).pow 2).add h1).congr_deriv ?_
    have := h0 x
    simp only [Pi.inv_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) s t
  simpa [holds, div_eq_mul_inv] using h3

/-- What `turns` says keeps a thing on its circle: nothing pushes it in or out. -/
theorem stays_round {r : ℝ} (hr : 3 / 2 < r) :
    turns r / r ^ 3 - 1 / (2 * r ^ 2) * (1 + 3 * turns r / r ^ 2) = 0 := by
  have h0 : r ≠ 0 := by linarith
  have h1 : 2 * r - 3 ≠ 0 := by linarith
  have h2 : turns r * (2 * r - 3) = r ^ 2 := div_mul_cancel₀ _ h1
  have h3 : turns r / r ^ 3 - 1 / (2 * r ^ 2) * (1 + 3 * turns r / r ^ 2)
      = (turns r * (2 * r - 3) - r ^ 2) / (2 * r ^ 4) := by
    field_simp
    ring
  rw [h3, h2, sub_self, zero_div]

/-- No circle needs less to go round with than the one at 3 radii, and so nothing goes round nearer for long: whatever loses
a little there has no circle left. -/
theorem last_circle {r : ℝ} (hr : 3 / 2 < r) : 3 ≤ turns r ∧ (turns r = 3 ↔ r = 3) := by
  have h1 : 0 < 2 * r - 3 := by linarith
  have h2 : turns r - 3 = (r - 3) ^ 2 / (2 * r - 3) := by
    have h0 : turns r * (2 * r - 3) = r ^ 2 := div_mul_cancel₀ _ h1.ne'
    rw [eq_div_iff h1.ne', sub_mul, h0]
    ring
  constructor
  · have : 0 ≤ (r - 3) ^ 2 / (2 * r - 3) := by positivity
    linarith
  · constructor
    · intro h
      have h3 : (r - 3) ^ 2 / (2 * r - 3) = 0 := by rw [← h2, h]; ring
      rcases div_eq_zero_iff.mp h3 with h4 | h4
      · have := pow_eq_zero_iff (two_ne_zero) |>.mp h4
        linarith
      · linarith
    · rintro rfl
      norm_num [turns]

/-- The time of the gas is slowed by where it is and by how fast it goes. -/
theorem gas_time {r : ℝ} (hr : r ≠ 0) : gas r = slow r - r ^ 2 * pace r := by
  unfold gas slow pace
  field_simp
  ring

/-- Nearer than where light goes round, nothing does. -/
theorem gas_iff {r : ℝ} (hr : 0 < r) : 0 < gas r ↔ 3 / 2 < r := by
  unfold gas
  rw [sub_pos, div_lt_one (by positivity)]
  constructor <;> intro h <;> linarith

/-- Behind the horizon nothing stands still, whatever holds it: each second of its own time takes it on toward the middle by
at least `sqrt (1/r - 1)`, which grows without end. `t`, `v` and `w` are how fast it goes in time, in or out, and round. -/
theorem inside_goes_on {r t v w : ℝ} (hr : 0 < r) (h1 : r < 1)
    (own : slow r * t ^ 2 - v ^ 2 / slow r - r ^ 2 * w ^ 2 = 1) : 1 / r - 1 ≤ v ^ 2 := by
  have hs : slow r < 0 := by
    unfold slow
    have := (one_lt_div hr).mpr h1
    linarith
  have h2 : 1 ≤ v ^ 2 / (-slow r) := by
    rw [div_neg]
    nlinarith [mul_nonneg (neg_nonneg.mpr hs.le) (sq_nonneg t), mul_nonneg (sq_nonneg r) (sq_nonneg w)]
  have h3 := (one_le_div (neg_pos.mpr hs)).mp h2
  unfold slow at h3
  linarith

end BlackHole
