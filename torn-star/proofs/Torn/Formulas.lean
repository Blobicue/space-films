import Mathlib

/-!
What the torn star is reckoned with, and nothing else. Lengths are in radii of the horizon and light goes one of them in one unit of time, so the
hole's mass is a half. Where a formula holds for any mass it has `M` in it, which then is the mass of the hole times the constant of gravity.
-/

namespace Torn

open Real

/-- How much of its time passes for what stands still at `r`, squared. -/
noncomputable def slow (r : ℝ) : ℝ := 1 - 1 / r

/-- How much faster or slower something goes outward, that goes outward at `v` and round at `w` (an angle in a unit of time), by the clock of
who is far away: `bends` in `live/star/src/sph.rs`. -/
noncomputable def outward (r v w : ℝ) : ℝ :=
  r * w ^ 2 - 1 / (2 * r ^ 2) * slow r + v ^ 2 / (2 * r ^ 2 * slow r) + v ^ 2 / (r ^ 2 * slow r) - w ^ 2

/-- And how much faster or slower it goes round. -/
noncomputable def round (r v w : ℝ) : ℝ := -2 * v * w / r + v * w / (r ^ 2 * slow r)

/-- How much of its own time passes in a unit of that far away, squared. -/
noncomputable def own (r v w : ℝ) : ℝ := slow r - v ^ 2 / slow r - r ^ 2 * w ^ 2

/-- What is left of 1, squared, for what goes outward when it falls from rest far away with so much turning `l`: how fast it goes outward by
its own clock, squared. Where this is less than 0 it never is. -/
noncomputable def left (l r : ℝ) : ℝ := 1 - slow r * (1 + l ^ 2 / r ^ 2)

/-- The energy of each bit of a star, for its mass: the star comes from rest far away and is at `r` as a whole, and the bit is `x` nearer. -/
noncomputable def energy (M r x : ℝ) : ℝ := 2 * M / r / 2 - M / (r - x)

/-- How long something needs to come back whose energy is `-e` for its mass (Kepler). -/
noncomputable def back (M e : ℝ) : ℝ := 2 * π * M / (2 * e) ^ (3 / 2 : ℝ)

/-- The energy, without its sign, of what comes back after `t`. -/
noncomputable def bound (M t : ℝ) : ℝ := (2 * π * M / t) ^ (2 / 3 : ℝ) / 2

/-- How much comes back in a unit of time, where `much e` is how much of the star has the energy `-e`, for each bit of energy. -/
noncomputable def returns (M : ℝ) (much : ℝ → ℝ) (t : ℝ) : ℝ := much (bound M t) * ((2 * π * M) ^ (2 / 3 : ℝ) / 3 * t ^ (-(5 / 3) : ℝ))

end Torn
