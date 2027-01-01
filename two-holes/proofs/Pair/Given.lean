import Pair.Formulas

/-!
How much two can give away in waves when they become one. Taken for granted is that the horizon of the one that is left is not smaller than both were together (Hawking,
1971), and how large that of a hole is (Kerr, 1963). How much they do give away is less, and only simulations say so: about 5 in 100.
-/

namespace Pair

open Real

theorem area_still {m : ℝ} (hm : 0 ≤ m) : area m 0 = 16 * π * m ^ 2 := by
  unfold area
  rw [zero_pow two_ne_zero, sub_zero, sqrt_sq hm]
  ring

/-- Turning makes a horizon smaller, down to half. -/
theorem area_le {m a : ℝ} (hm : 0 ≤ m) : area m a ≤ 16 * π * m ^ 2 := by
  have : √(m ^ 2 - a ^ 2) ≤ m := by
    rw [sqrt_le_left hm]
    nlinarith [sq_nonneg a]
  unfold area
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * π * m)]

theorem half_area_le {m a : ℝ} (hm : 0 ≤ m) : 8 * π * m ^ 2 ≤ area m a := by
  unfold area
  nlinarith [mul_nonneg (by positivity : 0 ≤ 8 * π * m) (sqrt_nonneg (m ^ 2 - a ^ 2))]

/-- Two that do not turn leave one that is at least as heavy as this, however it turns. -/
theorem left_at_least {m n M a : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m 0 + area n 0 ≤ area M a) :
    √(m ^ 2 + n ^ 2) ≤ M := by
  rw [area_still hm.le, area_still hn.le] at hawking
  have := hawking.trans (area_le hM)
  rw [sqrt_le_left hM]
  have p : 0 < 16 * π := by positivity
  exact le_of_mul_le_mul_left (by linarith) p

/-- So they give away at most `1 - 1 / √2` of all they weigh, and less than 29.3 in 100. Only two alike could give that much. -/
theorem most_given {m n M a : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m 0 + area n 0 ≤ area M a) :
    1 - M / (m + n) ≤ 1 - 1 / √2 ∧ 1 - 1 / √2 < 0.293 ∧ (1 - M / (m + n) = 1 - 1 / √2 → m = n) := by
  have l := left_at_least hm hn hM hawking
  have s : 0 < m + n := by positivity
  have two : 0 < √2 := by positivity
  have sq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have big : m ^ 2 + n ^ 2 ≤ M ^ 2 := (sqrt_le_left hM).mp l
  have half : (m + n) / √2 ≤ M := by
    refine (abs_le_of_sq_le_sq' ?_ hM).2
    rw [div_pow, sq2]
    nlinarith [sq_nonneg (m - n)]
  refine ⟨?_, ?_, fun e => ?_⟩
  · have : 1 / √2 ≤ M / (m + n) := by
      rw [div_le_div_iff₀ two s]
      rw [div_le_iff₀ two] at half
      linarith
    linarith
  · have : √2 < 1.4143 := by
      rw [sqrt_lt' (by norm_num)]
      norm_num
    have : 1 / 1.4143 < 1 / √2 := one_div_lt_one_div_of_lt two this
    norm_num at this ⊢
    linarith
  · have e' : M / (m + n) = 1 / √2 := by linarith
    rw [div_eq_div_iff s.ne' two.ne'] at e'
    have : 2 * M ^ 2 = (m + n) ^ 2 := by
      have := congrArg (· ^ 2) e'
      simp only [mul_pow, sq2] at this
      linarith
    have : (m - n) ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    linarith

/-- Two that turn may give more, as that is taken from too: but never more than half. -/
theorem most_of_any {m n M a b c : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m a + area n b ≤ area M c) :
    1 - M / (m + n) ≤ 1 / 2 := by
  have s : 0 < m + n := by positivity
  have all := (add_le_add (half_area_le (a := a) hm.le) (half_area_le (a := b) hn.le)).trans (hawking.trans (area_le hM))
  have p : 0 < 8 * π := by positivity
  have big : m ^ 2 + n ^ 2 ≤ 2 * M ^ 2 := le_of_mul_le_mul_left (by linarith) p
  have : (m + n) / 2 ≤ M := by
    refine (abs_le_of_sq_le_sq' ?_ hM).2
    nlinarith [sq_nonneg (m - n)]
  have : 1 / 2 ≤ M / (m + n) := by
    rw [le_div_iff₀ s]
    linarith
  linarith

end Pair
