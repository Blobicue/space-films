import Torn.Formulas

/-!
How each bit falls, when nothing but the hole pulls at it. The program reckons by the clock of who is far away. What is proved here is that this keeps
what has to be kept near a hole that does not turn, the energy and the turning, so it is the fall of general relativity and not one that only looks like it.
-/

namespace Torn

open Real

theorem slow_pos {r : ℝ} (h : 1 < r) : 0 < slow r := by
  unfold slow
  have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact h
  linarith

theorem slow_moves {r : ℝ → ℝ} {v t : ℝ} (hr : HasDerivAt r v t) (h : 1 < r t) :
    HasDerivAt (fun s => slow (r s)) (v / r t ^ 2) t := by
  have h0 : r t ≠ 0 := by linarith
  have h1 := (hr.inv h0).const_sub 1
  have e : (fun s => slow (r s)) = fun s => 1 - (r⁻¹) s := by funext s; simp [slow]
  rw [e]
  convert h1 using 1
  ring

/-- Its turning for its energy stays what it is. -/
theorem keeps_turning {r v w : ℝ → ℝ} {t : ℝ} (h : 1 < r t) (hr : HasDerivAt r (v t) t)
    (hw : HasDerivAt w (round (r t) (v t) (w t)) t) :
    HasDerivAt (fun s => r s ^ 2 * w s / slow (r s)) 0 t := by
  have hs := slow_pos h
  have h0 : r t ≠ 0 := by linarith
  have d := ((hr.pow 2).mul hw).div (slow_moves hr h) hs.ne'
  convert d using 1
  have hs' := hs.ne'
  simp only [round, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- And so does its energy: this is 1 over its square. -/
theorem keeps_energy {r v w : ℝ → ℝ} {t : ℝ} (h : 1 < r t) (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (outward (r t) (v t) (w t)) t) (hw : HasDerivAt w (round (r t) (v t) (w t)) t) :
    HasDerivAt (fun s => own (r s) (v s) (w s) / slow (r s) ^ 2) 0 t := by
  have hs := slow_pos h
  have h0 : r t ≠ 0 := by linarith
  have ds := slow_moves hr h
  have d := ((ds.sub ((hv.pow 2).div ds hs.ne')).sub ((hr.pow 2).mul (hw.pow 2))).div (ds.pow 2) (pow_ne_zero 2 hs.ne')
  refine HasDerivAt.congr_deriv (f := fun s => own (r s) (v s) (w s) / slow (r s) ^ 2) d ?_
  have e : r t * slow (r t) = r t - 1 := by unfold slow; field_simp
  have hs' := hs.ne'
  simp only [outward, round, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
  generalize slow (r t) = k at *
  have hk : r t = 1 / (1 - k) := by
    have : 1 - k ≠ 0 := by
      intro q
      have : k = 1 := by linarith
      rw [this] at e
      linarith
    field_simp
    linarith
  field_simp
  ring_nf
  linear_combination (4 * k ^ 2 * v t * r t ^ 2 * w t ^ 2) * e

/-- What falls from rest far away and turns by less than 2 is taken: nowhere on its way does it come to a stop to turn back. -/
theorem taken {l r : ℝ} (hl : 0 ≤ l) (h2 : l < 2) (hr : 0 < r) : 0 < left l r := by
  have e : left l r = (r ^ 2 - l ^ 2 * r + l ^ 2) / r ^ 3 := by
    unfold left slow
    field_simp
    ring
  rw [e]
  apply div_pos _ (by positivity)
  rcases hl.eq_or_lt with h | h
  · rw [← h]; nlinarith [pow_pos hr 2]
  · have : 0 < l ^ 2 * (4 - l ^ 2) := by apply mul_pos (by positivity); nlinarith
    nlinarith [sq_nonneg (2 * r - l ^ 2)]

/-- To be nearest at `p`, twice the horizon or further out, it has to turn by this much, as the program sends the star off. -/
theorem nearest {p l : ℝ} (hp : 2 ≤ p) (hl : l ^ 2 = p ^ 2 / (p - 1)) :
    left l p = 0 ∧ ∀ r, p < r → 0 < left l r := by
  have h1 : 0 < p - 1 := by linarith
  have e : ∀ r, 0 < r → left l r = (r - p) * (r * (p - 1) - p) / ((p - 1) * r ^ 3) := by
    intro r hr
    unfold left slow
    rw [hl]
    field_simp
    ring
  refine ⟨by rw [e p (by linarith)]; simp, fun r hr => ?_⟩
  rw [e r (by linarith)]
  have : 0 < r * (p - 1) - p := by nlinarith
  have h0 : 0 < r := by linarith
  have : 0 < r - p := by linarith
  positivity

end Torn
