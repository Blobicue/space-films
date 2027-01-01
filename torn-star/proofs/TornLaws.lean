import Torn.Formulas

/-!
# What is claimed of the torn star

To be read by people: each claim in one statement and no proof. `lake comparator` holds the proofs, which are in `Torn/`, to what stands here word for word.
What the names mean is in `Torn/Formulas.lean`, on a page. All of it is known physics (Hills 1975, Rees 1988, Phinney 1989); what is new is at most that a machine has
checked it. It speaks of formulas: `../live/star/README.md` says how near the program comes to them, and what of the film is not proved at all.
-/

namespace Torn

open Real Filter Topology

/-! ## How it falls -/

/-- Its turning for its energy stays what it is. -/
theorem keeps_turning {r v w : ℝ → ℝ} {t : ℝ} (h : 1 < r t) (hr : HasDerivAt r (v t) t)
    (hw : HasDerivAt w (round (r t) (v t) (w t)) t) :
    HasDerivAt (fun s => r s ^ 2 * w s / slow (r s)) 0 t := sorry

/-- And so does its energy: this is 1 over its square. -/
theorem keeps_energy {r v w : ℝ → ℝ} {t : ℝ} (h : 1 < r t) (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (outward (r t) (v t) (w t)) t) (hw : HasDerivAt w (round (r t) (v t) (w t)) t) :
    HasDerivAt (fun s => own (r s) (v s) (w s) / slow (r s) ^ 2) 0 t := sorry

/-- What falls from rest far away and turns by less than 2 is taken: nowhere on its way does it come to a stop to turn back. -/
theorem taken {l r : ℝ} (hl : 0 ≤ l) (h2 : l < 2) (hr : 0 < r) : 0 < left l r := sorry

/-- To be nearest at `p`, twice the horizon or further out, it has to turn by this much, as the program sends the star off. -/
theorem nearest {p l : ℝ} (hp : 2 ≤ p) (hl : l ^ 2 = p ^ 2 / (p - 1)) :
    left l p = 0 ∧ ∀ r, p < r → 0 < left l r := sorry

/-! ## How near is too near, and what becomes of each half -/

/-- Nearer than this, the hole pulls the near side of a star away from its middle harder than the star holds it. `M` is the mass of the hole and `m` of the star. -/
theorem too_close {M m R r : ℝ} (hM : 0 < M) (hR : 0 < R) (h : R < r) (near : m * r ^ 3 ≤ 2 * M * R ^ 3) :
    m / R ^ 2 < M / (r - R) ^ 2 - M / r ^ 2 := sorry

/-- Whether a star is torn where it can be seen, or only within the hole: the place where it is torn, `r³ = R³ M / m`, is outside of the horizon, `2 M`,
just for holes that are light enough. The heavier a hole, the gentler it is at its edge. -/
theorem seen_to_be_torn {M m R r : ℝ} (hM : 0 < M) (hm : 0 < m) (hr : 0 < r) (torn : r ^ 3 = R ^ 3 * (M / m)) :
    2 * M < r ↔ 8 * M ^ 2 * m < R ^ 3 := sorry

/-- The half that is nearer to the hole as the star comes apart stays with it, and the half that is further away is gone for good: each bit by itself. -/
theorem half_stays {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : x < r) : energy M r x < 0 ↔ 0 < x := sorry

/-- How much the bits of one star come to differ: by `M x / r²` at the least, for what is nearer by `x`. -/
theorem spread {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : x < r) : energy M r x ≤ -(M * x / r ^ 2) := sorry

/-! ## How the flare fades -/

variable {M : ℝ}

/-- `bound` is the other way round of `back`: what has that energy comes back just then. -/
theorem comes_back (hM : 0 < M) {t : ℝ} (ht : 0 < t) : back M (bound M t) = t := sorry

/-- What comes back in each bit of time is that which lies in each bit of energy, times how fast that goes by. -/
theorem goes_by (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bound M) (-((2 * π * M) ^ (2 / 3 : ℝ) / 3 * t ^ (-(5 / 3) : ℝ))) t := sorry

/-- **The flare fades as time to the power of -5/3 in the end**, for every star: all that is asked of it is that what is only just held, with next to no energy, is there, and that
there is no jump in how much of it. Were there none of it, the flare would fade faster. -/
theorem fades (hM : 0 < M) {much : ℝ → ℝ} (there : 0 < much 0) (even : ContinuousAt much 0) :
    0 < much 0 * ((2 * π * M) ^ (2 / 3 : ℝ) / 3) ∧
      Tendsto (fun t => returns M much t * t ^ (5 / 3 : ℝ)) atTop (𝓝 (much 0 * ((2 * π * M) ^ (2 / 3 : ℝ) / 3))) := sorry

/-- It fades just so from the beginning only if there is as much of each energy. -/
theorem fades_at_once (hM : 0 < M) {much : ℝ → ℝ} {k : ℝ}
    (so : ∀ t, 0 < t → returns M much t = k * ((2 * π * M) ^ (2 / 3 : ℝ) / 3 * t ^ (-(5 / 3) : ℝ))) : ∀ e, 0 < e → much e = k := sorry

/-- From one time to twice that, it loses a little more than two thirds of its light: between 31 and 32 of 100 are left. -/
theorem after_twice : (0.31 : ℝ) < 2 ^ (-(5 / 3) : ℝ) ∧ (2 : ℝ) ^ (-(5 / 3) : ℝ) < 0.32 := sorry

end Torn
