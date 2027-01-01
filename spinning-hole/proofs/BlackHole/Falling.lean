import BlackHole.Light
import BlackHole.Matter

/-!
What one sees who falls straight in from far away, through the horizon and on. At `r` such a one goes at `v`, with
`v² = 1/r`: slower than light outside of the horizon, and faster inside. `c` and `s` are the cosine and the sine of how far
aside of the middle one looks. By the measure of the eye, light that comes from there has `1 - v c` of the energy it had far away, goes
in or out at `c - v`, and passes by at `r s`.
-/

namespace BlackHole

/-- These are a way of light, by the same equation as from anywhere else, and there is nothing in it that ends at the horizon. -/
theorem falling_sight {r v c s : ℝ} (hr : 0 < r) (hv : v ^ 2 = 1 / r) (h : s ^ 2 + c ^ 2 = 1) :
    (c - v) ^ 2 = (1 - v * c) ^ 2 - slow r * (r * s) ^ 2 / r ^ 2 := by
  have h1 : slow r * (r * s) ^ 2 / r ^ 2 = (1 - v ^ 2) * s ^ 2 := by
    rw [hv]
    unfold slow
    field_simp
  have h2 : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [h1, h2]
  ring

/-- Inside of the horizon all light goes inward, whichever way one looks for it. So nothing is ever seen of what is deeper. -/
theorem nothing_comes_up {r v c : ℝ} (hr : 0 < r) (h1 : r < 1) (h0 : 0 < v) (hv : v ^ 2 = 1 / r) (hc : c ≤ 1) :
    c - v < 0 := by
  have : 1 < v ^ 2 := by rw [hv]; exact (one_lt_div hr).mpr h1
  nlinarith

theorem reach_gap {r : ℝ} (hr : r ≠ 0) : reach r - 1 = 4 / 27 * (r - 3 / 2) ^ 2 * (r + 3) / r := by
  unfold reach
  field_simp
  ring

/-- There is an edge of the shadow to be seen from everywhere, inside as well. -/
theorem reach_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ reach r := by
  have h : 0 ≤ 4 / 27 * (r - 3 / 2) ^ 2 * (r + 3) / r := by positivity
  linarith [reach_gap hr.ne']

/-- Where one looks at that edge, light would have passed far outside at the root of 27/4. -/
theorem falling_edge {r k v c s : ℝ} (hk : k ^ 2 = 4 / 27 * r ^ 2) (h : k * s + v * c = 1) :
    4 / 27 * (r * s) ^ 2 = (1 - v * c) ^ 2 := by
  have h1 : 1 - v * c = k * s := by linarith
  rw [h1, mul_pow, mul_pow, hk]
  ring

/-- One who falls through the horizon sees the edge of the shadow 42 degrees aside of the middle, whose cosine is 23/31. -/
theorem at_horizon : 4 / 27 * (1 - (23 / 31 : ℝ) ^ 2) = (1 - 23 / 31) ^ 2 := by norm_num

/-- Light from outside still finds one who is inside: what passes nearer than the root of 27/4 has no place to turn round. -/
theorem still_seen {u w q : ℝ} (hu : 0 ≤ u) (hq : 4 / 27 < q) (h : w ^ 2 + bend u = q) : w ≠ 0 :=
  no_way_back hu hq h

/-- `y` is the root of how far out one is. The third power of it runs down evenly by one's own watch, -/
theorem sinks (y : ℝ → ℝ) (h0 : ∀ t, y t ≠ 0) (hy : ∀ t, HasDerivAt y (-(1 / (2 * y t ^ 2))) t) (t : ℝ) :
    y t ^ 3 = y 0 ^ 3 - 3 / 2 * t := by
  have h : ∀ x, HasDerivAt (fun x => y x ^ 3 + 3 / 2 * x) 0 x := by
    intro x
    refine (((hy x).pow 3).add ((hasDerivAt_id x).const_mul (3 / 2))).congr_deriv ?_
    have := h0 x
    push_cast
    field_simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  simp only [mul_zero, add_zero] at h3
  linarith

/-- so that nobody falls for ever: from the horizon it is two thirds of what light needs for one radius. -/
theorem not_for_ever (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (-(1 / (2 * y t ^ 2))) t) : ¬ ∀ t, 0 < y t := by
  intro h
  have h1 := sinks y (fun t => (h t).ne') hy (2 / 3 * y 0 ^ 3)
  have h2 : 0 < y (2 / 3 * y 0 ^ 3) ^ 3 := pow_pos (h _) 3
  linarith

/-- There is no last rung: what pulls things apart, `1/r³`, is more than any number, if one goes near enough. -/
theorem no_last_rung (most : ℝ) : ∃ r : ℝ, 0 < r ∧ most < 1 / r ^ 3 := by
  refine ⟨1 / (|most| + 2), by positivity, ?_⟩
  have h : 1 / (1 / (|most| + 2)) ^ 3 = (|most| + 2) ^ 3 := by field_simp
  rw [h]
  have h1 := le_abs_self most
  have h2 := abs_nonneg most
  nlinarith [mul_nonneg h2 h2, mul_nonneg (mul_nonneg h2 h2) h2]

end BlackHole
