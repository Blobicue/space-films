import BlackHole.Round

/-!
What becomes of light that has fallen into a hole that turns. Between its two horizons all of it goes on inward (`one_way`). But within the inner one it is
pushed out again: light that goes up and down through the plane of the gas, however little, never comes to the middle (`never_middle`). It turns back
before, and by the equations it then leaves through a white hole, into some other place. A hole that a star has become has no such way out, and what is
within its inner horizon is not known. So the program stops there: `hole.js` follows no light any further.

That is Carter's finding of 1968, too. Only light in the plane, for which `q = 0`, can come to the ring that the middle is.
-/

namespace BlackHole.Middle

open Real Set BlackHole.Round

/-- Between the horizons no light turns back. What has to be more than 0 here is Carter's other number, which no light has less than 0, and only light that goes
straight in or out along with the hole has 0. -/
theorem one_way {M a l q r : ℝ} (k : 0 < q + (l - a) ^ 2) (between : r ^ 2 - 2 * M * r + a ^ 2 < 0) : 0 < push M a l q r := by
  have := mul_pos_of_neg_of_neg between (neg_lt_zero.mpr k)
  have s := sq_nonneg (r ^ 2 + a ^ 2 - a * l)
  unfold push
  linarith

/-- Within the inner horizon, at `i`, there is a distance `ρ` from the middle that no light with these numbers comes nearer than. -/
theorem never_middle {M a l q i : ℝ} (ha : a ≠ 0) (hq : 0 < q) (hi : 0 < i) (inner : i ^ 2 - 2 * M * i + a ^ 2 = 0) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ i ∧ push M a l q ρ = 0 ∧ ∀ r, 0 ≤ r → r < ρ → push M a l q r < 0 := by
  have c : Continuous (push M a l q) := by unfold push; fun_prop
  have at_0 : push M a l q 0 < 0 := by
    have : push M a l q 0 = -(a ^ 2 * q) := by unfold push; ring
    rw [this]
    have : 0 < a ^ 2 * q := by positivity
    linarith
  have at_i : 0 ≤ push M a l q i := by
    unfold push
    rw [inner, zero_mul, sub_zero]
    exact sq_nonneg _
  obtain ⟨ρ, ⟨⟨h0, hρ⟩, h1⟩, least⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const c)).exists_isLeast
    (⟨i, ⟨hi.le, le_rfl⟩, at_i⟩ : (Icc 0 i ∩ {r | 0 ≤ push M a l q r}).Nonempty)
  have ρ0 : 0 < ρ := lt_of_le_of_ne h0 fun e => by rw [← e] at h1; exact absurd at_0 (not_lt.mpr h1)
  have low : ∀ r, 0 ≤ r → r < ρ → push M a l q r < 0 := fun r r0 r1 => by
    by_contra n
    exact absurd (least ⟨⟨r0, r1.le.trans hρ⟩, not_lt.mp n⟩) (not_le.mpr r1)
  refine ⟨ρ, ρ0, hρ, ?_, low⟩
  obtain ⟨r, ⟨r0, r1⟩, e⟩ := intermediate_value_Icc h0 c.continuousOn ⟨at_0.le, h1⟩
  rcases r1.lt_or_eq with h | h
  · exact absurd e (low r r0 h).ne
  · rwa [h] at e

end BlackHole.Middle
