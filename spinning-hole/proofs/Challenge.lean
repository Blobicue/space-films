import Mathlib

/-!
What `BlackHole/Law.lean` and `BlackHole/Rate.lean` prove about light beside a black hole that turns almost as fast as it can, by itself: all definitions and the two statements, and
nothing of the proofs. Who wants to know what is claimed needs to read only this. `lake comparator --paranoid`, in this folder, checks that the proofs
prove just this, that they have no gap and rest on no axioms but Lean's own three, and has them checked again by programs that others wrote.

No program can tell if the definitions say what they are meant to. That is for a person, who can hold them to Bardeen (1973) or to Chandrasekhar, The Mathematical
Theory of Black Holes (1983), chapter 7.

In all definitions the mass is 1/2, so that a hole that does not turn has its horizon at 1. `a` is how fast the hole turns, from 0 to 1/2; `b` how far
aside the light passes, its turning over its energy; and `u` is 1 over how far out it is. The light stays in the plane of the equator.
-/

namespace BlackHole

-- What is open, and in which order the four come, is as in `BlackHole/Turning.lean`: only then are they the same to the last hidden part.
open Real Set Filter Topology MeasureTheory intervalIntegral

/-- `(dr/dλ)²` for light of energy 1, where `λ` is what the way is told by: `1 + (a² - b²) / r² + 2M (b - a)² / r³`. -/
def depth (a b u : ℝ) : ℝ := 1 + (a ^ 2 - b ^ 2) * u ^ 2 + (b - a) ^ 2 * u ^ 3

/-- `r² dφ/dλ`, which is `((1 - 2M/r) b + 2M a/r) / (1 - 2M/r + a²/r²)`. Over the root of `depth` that is `dφ/du`, but for its sign. -/
noncomputable def goes_round (a b u : ℝ) : ℝ := (b - (b - a) * u) / (1 - u + a ^ 2 * u ^ 2)

/-- How far aside light passes, going the way the hole turns, that turns back at `u = m`: one of the two `b` for which `depth a b m = 0`. -/
noncomputable def passing (a m : ℝ) : ℝ := a + 1 / (m * (a * m + √(1 - m + a ^ 2 * m ^ 2)))

/-- The angle that this light turns by between where it turns back, at `u = m`, and `us`: `∫ goes_round / √depth du`. It is written by `y`, with `u = m - y²`, as the
root is 0 at one end. -/
noncomputable def round_leg (a us m : ℝ) : ℝ := ∫ y in (0 : ℝ)..√(m - us), 2 * y * goes_round a (passing a m) (m - y ^ 2) / √(depth a (passing a m) (m - y ^ 2))

/-- Here the mass is 1, as in the papers, so all lengths are twice as large as in the definitions. The hole turns with `√(1 - κ²)`. Light sets out from `rs` and is
seen at `ro`; it comes as near as `r₀`, and turns by `T` in all. The edge of the dark is at `bc`, for the light that can only just go round, at `rc`, close to the horizon
of the fastest. (Light that goes against the hole goes round at some other place, far out, at 4.)

However small a part `η` is allowed, and however large a `B`: for every hole near enough to the fastest, and all light that comes near enough to it, turns
far enough and has `κ T ≤ B`, `b - bc` is `2 √3 κ / (e ^ (κ T) - 1)` to within that part. How near and how far is the same for all of them. -/
theorem Between.as_in_the_papers {rs ro η B : ℝ} (hs : 1 < rs) (ho : 1 < ro) (hη : 0 < η) (hB : 0 < B) :
    ∃ κ₀ Θ h, 0 < κ₀ ∧ 0 < Θ ∧ 0 < h ∧ ∀ κ, 0 < κ → κ < κ₀ → ∃ rc bc, 1 < rc ∧ rc < 1 + h ∧
      (∀ r, 0 < r → depth (√(1 - κ ^ 2) / 2) (bc / 2) (2 / r) = (1 - rc / r) ^ 2 * (1 + 2 * (rc / r))) ∧
      ∀ r₀, rc < r₀ → r₀ < 1 + h → ∃ b, bc < b ∧ b = 2 * passing (√(1 - κ ^ 2) / 2) (2 / r₀) ∧ depth (√(1 - κ ^ 2) / 2) (b / 2) (2 / r₀) = 0 ∧
        ∀ T, T = round_leg (√(1 - κ ^ 2) / 2) (2 / rs) (2 / r₀) + round_leg (√(1 - κ ^ 2) / 2) (2 / ro) (2 / r₀) → Θ ≤ T → κ * T ≤ B →
          |(b - bc) / (2 * √3 * κ / (exp (κ * T) - 1)) - 1| ≤ η := by
  sorry

/-- The same with numbers for how near and how far apart. For every hole with `κ ≤ 1 / 1000`, and all light that turns back closer than `1 + 1 / 400` and goes
from and to places outside of `51 / 50`: the angle `T` is no more than `5000 log (2 / (b - bc))` from `log (1 + 2 √3 κ / (b - bc)) / κ`. And while
`5000 κ log (2 / (b - bc))` is at most 1, `b - bc` is where the law puts it but for a part of `5000 (2 κ + (b - bc)) log (2 / (b - bc))`. -/
theorem Between.how_fast {rs ro κ : ℝ} (hs : 51 / 50 ≤ rs) (ho : 51 / 50 ≤ ro) (k0 : 0 < κ) (k1 : κ ≤ 1 / 1000) : ∃ rc bc, 1 < rc ∧ rc < 1 + 1 / 400 ∧
    (∀ r, 0 < r → depth (√(1 - κ ^ 2) / 2) (bc / 2) (2 / r) = (1 - rc / r) ^ 2 * (1 + 2 * (rc / r))) ∧
    ∀ r₀, rc < r₀ → r₀ < 1 + 1 / 400 → ∃ b, bc < b ∧ b = 2 * passing (√(1 - κ ^ 2) / 2) (2 / r₀) ∧ depth (√(1 - κ ^ 2) / 2) (b / 2) (2 / r₀) = 0 ∧
      ∀ T, T = round_leg (√(1 - κ ^ 2) / 2) (2 / rs) (2 / r₀) + round_leg (√(1 - κ ^ 2) / 2) (2 / ro) (2 / r₀) →
        |T - log (1 + 2 * √3 * κ / (b - bc)) / κ| ≤ 5000 * log (2 / (b - bc)) ∧
        (5000 * κ * log (2 / (b - bc)) ≤ 1 →
          |(b - bc) / (2 * √3 * κ / (exp (κ * T) - 1)) - 1| ≤ 5000 * (2 * κ + (b - bc)) * log (2 / (b - bc))) := by
  sorry

end BlackHole
