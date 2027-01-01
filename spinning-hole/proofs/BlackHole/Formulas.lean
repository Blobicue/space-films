import Mathlib

/-!
The formulas of a black hole that does not turn, as `../../scene/src/hole.rs` and `../../live/app/hole.js` use them. Lengths
are in radii of its horizon and light goes one of them in one unit of time, so that its mass is a half. They are written for
any field: over the real numbers they are what the proofs are about, and over the fractions they are what `Exact.lean`
writes down for the tests of the program.
-/

namespace BlackHole

variable {K : Type*} [Field K]

/-- How much of its time passes for one who stands still at `r`, squared. -/
def slow (r : K) : K := 1 - 1 / r

/-- What bends light, by 1 over how far out it is: `(du/dangle)² + bend u` stays what it was, `1/b²`. -/
def bend (u : K) : K := u ^ 2 - u ^ 3

/-- The sine, squared, of how far aside of the middle the edge of the shadow is seen by one who stands at `r`. -/
def shadow (r : K) : K := 27 / 4 * slow r / r ^ 2

/-- How fast the gas goes round at `r`, as an angle in a unit of time, squared. -/
def pace (r : K) : K := 1 / (2 * r ^ 3)

/-- How much of its time passes for the gas that goes round at `r`, squared. -/
def gas (r : K) : K := 1 - 3 / (2 * r)

/-- How much a thing has to go round with, to stay on a circle at `r`, squared, for each of its kilograms. -/
def turns (r : K) : K := r ^ 2 / (2 * r - 3)

/-- What holds a thing that falls, and has so much to go round with: `(dr/dtime)² + holds h r` stays what it was. -/
def holds (h r : K) : K := (1 - 1 / r) * (1 + h / r ^ 2)

/-- How plainly the edge of the shadow is seen by one who falls straight in from far away, at `r`: with `k² = 4/27 r²` and
`v² = 1/r`, how fast one falls, it is where `k sin + v cos = 1`, and this is `k² + v²`. -/
def reach (r : K) : K := 4 / 27 * r ^ 2 + 1 / r

end BlackHole
