import BlackHole.Light
import BlackHole.Matter
import BlackHole.Falling

/-!
How near one may come. The program lets nobody stand nearer than `nearest` or fall deeper than `deepest`, and its tests hold
it to the numbers that stand here. To come closer, make them smaller and prove the ladders again; `check.sh` refuses a change that goes back out.

The rungs, from outside in:
1. to stand at 1.05 radii (`ladder`);
2. to fall through the horizon, as nobody stands there (`stands_iff`), down to a tenth of a radius;
3. to fall on, down to a hundredth of one (`ladder_in`, here);
4. deeper and deeper. There is no last rung (`no_last_rung`): `r = 0` is where the formulas themselves end.
-/

namespace BlackHole

/-- The nearest one may stand to look at it, in radii. -/
def nearest : ℚ := 21 / 20

/-- From there outward one can stand still, and the edge of the shadow is somewhere to look. -/
theorem ladder {r : ℝ} (hr : (nearest : ℝ) ≤ r) : 0 < slow r ∧ 0 < shadow r ∧ shadow r ≤ 1 := by
  have h1 : 1 < r := lt_of_lt_of_le (by norm_num [nearest]) hr
  have h0 : 0 < r := by linarith
  have hs := (stands_iff h0).mpr h1
  refine ⟨hs, ?_, shadow_le_one h0⟩
  unfold shadow
  positivity

/-- The deepest that one who falls is followed, in radii. -/
def deepest : ℚ := 1 / 100

/-- From there outward one who falls sees an edge of the shadow, and goes on falling. -/
theorem ladder_in {r : ℝ} (hr : (deepest : ℝ) ≤ r) : 0 < r ∧ 1 ≤ reach r := by
  have h0 : 0 < r := lt_of_lt_of_le (by norm_num [deepest]) hr
  exact ⟨h0, reach_ge_one h0⟩

end BlackHole
