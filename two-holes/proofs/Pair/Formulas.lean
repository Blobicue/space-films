import Mathlib

/-!
Two black holes that go round each other and become one (`scene/src/pair.rs`): the formulas that are proved about. Lengths and times are in those of the mass of
both, so that it is 1, and `ν` is the share of the two, `m₁ m₂ / (m₁ + m₂)²`: a quarter for two alike, and less otherwise.
-/

namespace Pair

open Real

/-- How fast two that are `r` apart come closer, slowly, on a circle: what Einstein's formula for the waves takes from Newton's for the energy (Peters, 1964). -/
noncomputable def closing (ν r : ℝ) : ℝ := -(64 / 5 * ν / r ^ 3)

/-- How long they have left. The first number is that for two alike, and is written down for the tests. -/
noncomputable def lasts (ν r : ℝ) : ℝ := 5 / 256 * r ^ 4 / ν

/-- How fast they go round: Kepler's third law. -/
noncomputable def pace (r : ℝ) : ℝ := 1 / (r * √r)

/-- How large the horizon of a hole of a mass `m` is that turns by `a`, a length from 0 to `m`. -/
noncomputable def area (m a : ℝ) : ℝ := 8 * π * m * (m + √(m ^ 2 - a ^ 2))

/-- A direction of space and time, time first, and how two go along each other far from everything. -/
def along (u v : Fin 4 → ℝ) : ℝ := -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
def flip (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![-u 0, u 1, u 2, u 3]
/-- A push against a way. -/
def push (p v : Fin 4 → ℝ) : ℝ := p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3

/-- The space of two holes laid together (Kerr and Schild, 1965, for one; Combi and Ressler, 2024, for two): `f` and `h` are how much each does, `l` and `k` the light that
falls into each. What it makes of a way is a push. -/
def bends (f h : ℝ) (l k v : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => flip v i + f * l i * push l v + h * k i * push k v

/-- What is left of space between the two: at 0 it is none any more. -/
def whole (f h g : ℝ) : ℝ := 1 - g ^ 2 * f * h

/-- Which way light goes that has a push `p`: as in the program. -/
noncomputable def goes (f h : ℝ) (l k p : Fin 4 → ℝ) : Fin 4 → ℝ := fun i =>
  flip p i - f * ((along l p - along l k * h * along k p) / whole f h (along l k)) * flip l i
    - h * ((along k p - along l k * f * along l p) / whole f h (along l k)) * flip k i

end Pair
