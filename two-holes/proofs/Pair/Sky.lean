import Pair.Formulas

/-!
The space that the light is followed through: two holes laid together. That the program goes by it rightly (`way_right`), that it is exact once both are
in one place (`one_at_last`), and where it ends to be one: right between two alike, as soon as they are 4 apart (`between`). This space is not one that
Einstein's equations allow, but near to one while the two are far from each other. How near is measured and not proved.
-/

namespace Pair

theorem flip_zero (u : Fin 4 → ℝ) : flip u 0 = -u 0 := rfl
theorem flip_one (u : Fin 4 → ℝ) : flip u 1 = u 1 := rfl
theorem flip_two (u : Fin 4 → ℝ) : flip u 2 = u 2 := rfl
theorem flip_three (u : Fin 4 → ℝ) : flip u 3 = u 3 := rfl

/-- How a way put together of three, as light's is, goes along with a push, and what it is with its time turned round. -/
theorem push_mix (c d : ℝ) (q l k p : Fin 4 → ℝ) :
    push q (fun i => flip p i - c * flip l i - d * flip k i) = along q p - c * along q l - d * along q k := by
  simp only [push, flip_zero, flip_one, flip_two, flip_three, along]
  ring

theorem flip_mix (c d : ℝ) (l k p : Fin 4 → ℝ) (i : Fin 4) : flip (fun i => flip p i - c * flip l i - d * flip k i) i = p i - c * l i - d * k i := by
  match i with
  | 0 => simp only [flip_zero]; ring
  | 1 => simp only [flip_one]
  | 2 => simp only [flip_two]
  | 3 => simp only [flip_three]

theorem along_comm (u v : Fin 4 → ℝ) : along u v = along v u := by
  unfold along
  ring

/-- Which way light goes, by its push, is the way that has just that push in this space: nothing is left out. -/
theorem way_right {f h : ℝ} {l k : Fin 4 → ℝ} (hl : along l l = 0) (hk : along k k = 0) (hw : whole f h (along l k) ≠ 0) (p : Fin 4 → ℝ) :
    bends f h l k (goes f h l k p) = p := by
  obtain ⟨g, hg⟩ : ∃ g, g = along l k := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = along l p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = along k p := ⟨_, rfl⟩
  rw [← hg] at hw
  have one : push l (goes f h l k p) = a - h * ((b - g * f * a) / whole f h g) * g := by
    have e : push l (goes f h l k p) = _ := push_mix _ _ l l k p
    rw [hl, ← hg, ← ha, ← hb] at e
    rw [e]
    ring
  have two : push k (goes f h l k p) = b - f * ((a - g * h * b) / whole f h g) * g := by
    have e : push k (goes f h l k p) = _ := push_mix _ _ k l k p
    rw [hk, along_comm k l, ← hg, ← ha, ← hb] at e
    rw [e]
    ring
  have m : f * (a - h * ((b - g * f * a) / whole f h g) * g) = f * ((a - g * h * b) / whole f h g) := by
    field_simp
    unfold whole
    ring
  have n : h * (b - f * ((a - g * h * b) / whole f h g) * g) = h * ((b - g * f * a) / whole f h g) := by
    field_simp
    unfold whole
    ring
  have flips : ∀ i, flip (goes f h l k p) i = p i - f * ((a - g * h * b) / whole f h g) * l i - h * ((b - g * f * a) / whole f h g) * k i := by
    intro i
    have e : flip (goes f h l k p) i = _ := flip_mix _ _ l k p i
    rw [← hg, ← ha, ← hb] at e
    exact e
  funext i
  simp only [bends]
  rw [flips, one, two]
  linear_combination l i * m + k i * n

/-- Both in one place, each with half of it, are one hole, whatever it is like. -/
theorem one_at_last (f : ℝ) (l v : Fin 4 → ℝ) : bends (f / 2) (f / 2) l l v = bends f 0 l l v := by
  funext i
  simp only [bends]
  ring

/-- Two alike that stand still, `d` apart: right between them light falls into both, one way and the other, and each does `2 / d`. Space is left there just as long
as they are more than 4 apart. -/
theorem between {d : ℝ} (hd : 0 < d) :
    along ![1, 1, 0, 0] ![1, -1, 0, 0] = -2 ∧ (0 < whole (2 / d) (2 / d) (-2) ↔ 4 < d) := by
  refine ⟨by simp [along]; norm_num, ?_⟩
  have e : whole (2 / d) (2 / d) (-2) = (d ^ 2 - 16) / d ^ 2 := by
    unfold whole
    field_simp
    ring
  rw [e, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> nlinarith

end Pair
