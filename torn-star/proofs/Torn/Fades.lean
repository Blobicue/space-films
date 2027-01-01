import Torn.Formulas

/-!
How the flare fades. What comes back later had less energy to lose, and there is ever less of it: in the end as time to the power of -5/3, for every star some of which is only just held.
It is taken for granted that each bit goes its own way once the star is torn (Kepler), and that it shines as it comes back. The program does not take that for granted.
-/

namespace Torn

open Real Filter Topology

variable {M : ℝ}

theorem bound_pos (hM : 0 < M) {t : ℝ} (ht : 0 < t) : 0 < bound M t := by unfold bound; positivity

/-- `bound` is the other way round of `back`: what has that energy comes back just then. -/
theorem comes_back (hM : 0 < M) {t : ℝ} (ht : 0 < t) : back M (bound M t) = t := by
  have h : 0 < 2 * π * M / t := by positivity
  unfold back bound
  rw [mul_div_cancel₀ _ (two_ne_zero), ← rpow_mul h.le]
  norm_num
  field_simp

theorem bound_eq (hM : 0 < M) {t : ℝ} (ht : 0 < t) : bound M t = (2 * π * M) ^ (2 / 3 : ℝ) / 2 * t ^ (-(2 / 3) : ℝ) := by
  unfold bound
  rw [div_rpow (by positivity) ht.le, rpow_neg ht.le]
  ring

/-- What comes back in each bit of time is that which lies in each bit of energy, times how fast that goes by. -/
theorem goes_by (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bound M) (-((2 * π * M) ^ (2 / 3 : ℝ) / 3 * t ^ (-(5 / 3) : ℝ))) t := by
  have d := (hasDerivAt_rpow_const (x := t) (p := (-(2 / 3) : ℝ)) (Or.inl ht.ne')).const_mul ((2 * π * M) ^ (2 / 3 : ℝ) / 2)
  have same : bound M =ᶠ[𝓝 t] fun s => (2 * π * M) ^ (2 / 3 : ℝ) / 2 * s ^ (-(2 / 3) : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs using bound_eq hM hs
  refine (d.congr_of_eventuallyEq same).congr_deriv ?_
  have : (-(2 / 3) : ℝ) - 1 = -(5 / 3) := by norm_num
  rw [this]
  ring

/-- **The flare fades as time to the power of -5/3 in the end**, for every star: all that is asked of it is that what is only just held, with next to no energy, is there, and that
there is no jump in how much of it. Were there none of it, the flare would fade faster. -/
theorem fades (hM : 0 < M) {much : ℝ → ℝ} (there : 0 < much 0) (even : ContinuousAt much 0) :
    0 < much 0 * ((2 * π * M) ^ (2 / 3 : ℝ) / 3) ∧
      Tendsto (fun t => returns M much t * t ^ (5 / 3 : ℝ)) atTop (𝓝 (much 0 * ((2 * π * M) ^ (2 / 3 : ℝ) / 3))) := by
  refine ⟨by positivity, ?_⟩
  have small : Tendsto (bound M) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (2 / 3 : ℝ)) (by norm_num)).const_mul ((2 * π * M) ^ (2 / 3 : ℝ) / 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (bound_eq hM ht).symm
  have h := (even.tendsto.comp small).mul_const ((2 * π * M) ^ (2 / 3 : ℝ) / 3)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have one : t ^ (-(5 / 3) : ℝ) * t ^ (5 / 3 : ℝ) = 1 := by rw [← rpow_add ht]; norm_num
  simp only [returns, Function.comp_apply]
  linear_combination (-(much (bound M t) * ((2 * π * M) ^ (2 / 3 : ℝ) / 3))) * one

/-- It fades just so from the beginning only if there is as much of each energy. -/
theorem fades_at_once (hM : 0 < M) {much : ℝ → ℝ} {k : ℝ}
    (so : ∀ t, 0 < t → returns M much t = k * ((2 * π * M) ^ (2 / 3 : ℝ) / 3 * t ^ (-(5 / 3) : ℝ))) : ∀ e, 0 < e → much e = k := by
  intro e he
  have ht : 0 < back M e := by unfold back; positivity
  have same : bound M (back M e) = e := by
    have h : 2 * π * M / back M e = (2 * e) ^ (3 / 2 : ℝ) := by unfold back; field_simp
    unfold bound
    rw [h, ← rpow_mul (by positivity)]
    norm_num
  have h := so _ ht
  unfold returns at h
  rw [same] at h
  exact mul_right_cancel₀ (by positivity) h

/-- From one time to twice that, it loses a little more than two thirds of its light: between 31 and 32 of 100 are left. -/
theorem after_twice : (0.31 : ℝ) < 2 ^ (-(5 / 3) : ℝ) ∧ (2 : ℝ) ^ (-(5 / 3) : ℝ) < 0.32 := by
  have h : ((2 : ℝ) ^ (-(5 / 3) : ℝ)) ^ 3 = 1 / 32 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have p : 0 < (2 : ℝ) ^ (-(5 / 3) : ℝ) := by positivity
  constructor
  · by_contra q
    have := pow_le_pow_left₀ p.le (not_lt.mp q) 3
    rw [h] at this
    norm_num at this
  · by_contra q
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp q) 3
    rw [h] at this
    norm_num at this

end Torn
