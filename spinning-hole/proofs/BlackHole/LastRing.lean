import BlackHole.Falling

/-!
What the last light looks like. The nearer to the middle one has fallen, the more of all there is outside is seen in one thin bright ring around one,
right to the side. `c` and `s` are the cosine and the sine of how far aside of the middle one looks, at `r`, as in `Falling.lean`; `sees` is how much of
the energy that the light had far away is left of it, turned over: how many times bluer it is.

Light that comes from there would have passed the hole at `r s sees` without falling in. All that would pass at `β` or further out is seen between
`√r (1 - r / β)` and `√r` (`squeezed`), so in the end in no width at all, at a right angle, and as blue as one likes (`last_ring`). Above that ring is only
what comes nearly straight down (`above`), and below it nothing.
-/

namespace BlackHole

open Real

/-- How many times bluer light is seen by one who falls, at `r`, that comes from where the cosine is `c`. -/
noncomputable def sees (r c : ℝ) : ℝ := 1 / (1 - c / √r)

/-- Light that is seen at all, and would pass at `β` or further out, comes from a band as narrow as `r √r / β`, and is at least `β / r` times bluer. -/
theorem squeezed {r c s β : ℝ} (hr : 0 < r) (hβ : 0 < β) (h : s ^ 2 + c ^ 2 = 1) (hl : 0 < sees r c) (hb : β ≤ r * s * sees r c) :
    √r * (1 - r / β) ≤ c ∧ c < √r ∧ β / r ≤ sees r c := by
  have q : 0 < √r := sqrt_pos.mpr hr
  have e : 0 < 1 - c / √r := one_div_pos.mp hl
  have s1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  have b : β / r ≤ sees r c := by
    rw [div_le_iff₀ hr]
    have : r * s * sees r c ≤ r * 1 * sees r c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 hr.le) hl.le
    linarith
  have a : 1 - c / √r ≤ r / β := by
    have := one_div_le_one_div_of_le (div_pos hβ hr) b
    unfold sees at this
    rwa [one_div_one_div, one_div_div] at this
  refine ⟨?_, ?_, b⟩
  · have : 1 - r / β ≤ c / √r := by linarith
    rw [le_div_iff₀ q] at this
    linarith
  · have : c / √r < 1 := by linarith
    rwa [div_lt_one q] at this

/-- Above that ring is only light that comes nearer to straight down than `β`. -/
theorem above {r c s β : ℝ} (hr : 0 < r) (hβ : 0 < β) (h : s ^ 2 + c ^ 2 = 1) (hl : 0 < sees r c) (hc : c < √r * (1 - r / β)) : r * s * sees r c < β := by
  by_contra n
  exact absurd (squeezed hr hβ h hl (not_lt.mp n)).1 (not_le.mpr hc)

/-- In the end all of that is seen in a ring of no width right to the side, and as blue as one likes. -/
theorem last_ring {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ r₀, 0 < r₀ ∧ ∀ r c s : ℝ, 0 < r → r < r₀ → s ^ 2 + c ^ 2 = 1 → 0 < sees r c → β ≤ r * s * sees r c → |c| < ε ∧ 1 / ε < sees r c := by
  refine ⟨min β (min (ε ^ 2) (β * ε)), by positivity, fun r c s hr h0 h hl hb => ?_⟩
  obtain ⟨a1, a2⟩ := lt_min_iff.mp h0
  obtain ⟨a3, a4⟩ := lt_min_iff.mp a2
  obtain ⟨b1, b2, b3⟩ := squeezed hr hβ h hl hb
  have q : √r < ε := (sqrt_lt' hε).mpr a3
  have c0 : 0 ≤ c := (mul_nonneg (sqrt_nonneg r) (sub_nonneg.mpr ((div_le_one hβ).mpr a1.le))).trans b1
  refine ⟨by rw [abs_of_nonneg c0]; exact b2.trans q, lt_of_lt_of_le ?_ b3⟩
  rw [div_lt_div_iff₀ hε hr]
  linarith

end BlackHole
