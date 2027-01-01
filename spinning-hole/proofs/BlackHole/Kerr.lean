import Mathlib

/-!
A black hole that turns (Kerr, 1963), in the coordinates of Boyer and Lindquist. `M` is its mass and `a` how much it turns for
each part of it. Everything here is about any mass and any turning.

Light and falling things go by Hamilton's equations for `energy`, half of the inverse metric times the momentum twice. A hole
that turns is no longer round, so that one number that is kept is missing: only how much a thing turns about the axis stays, and not how
it is tilted. Carter found in 1968 that there is a fourth nonetheless, which nothing in the look of the hole tells of. It is
what makes the ways of light calculable, and `carter_keeps` is that it is so.
-/

namespace BlackHole.Kerr

open Real

variable (M a : ℝ)

/-- 0 at the horizons. -/
noncomputable def D (r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- What a circle of latitude is stretched by. -/
noncomputable def S (r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- The metric, for time, how far out, the angle from the axis, and the angle around it. -/
noncomputable def metric (r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - 2 * M * r / S a r θ), 0, 0, -(2 * M * a * r * sin θ ^ 2 / S a r θ);
     0, S a r θ / D M a r, 0, 0;
     0, 0, S a r θ, 0;
     -(2 * M * a * r * sin θ ^ 2 / S a r θ), 0, 0,
       (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / S a r θ) * sin θ ^ 2]

/-- Its inverse. -/
noncomputable def inverse (r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(((r ^ 2 + a ^ 2) ^ 2 - D M a r * a ^ 2 * sin θ ^ 2) / (S a r θ * D M a r)), 0, 0,
       -(2 * M * a * r / (S a r θ * D M a r));
     0, D M a r / S a r θ, 0, 0;
     0, 0, 1 / S a r θ, 0;
     -(2 * M * a * r / (S a r θ * D M a r)), 0, 0,
       (D M a r - a ^ 2 * sin θ ^ 2) / (S a r θ * D M a r * sin θ ^ 2)]

theorem inverse_is {r θ : ℝ} (hD : D M a r ≠ 0) (hS : S a r θ ≠ 0) (hs : sin θ ≠ 0) :
    metric M a r θ * inverse M a r θ = 1 := by
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by rw [cos_sq']
  have eS : S a r θ = r ^ 2 + a ^ 2 * (1 - sin θ ^ 2) := by rw [S, hc]
  have eD : D M a r = r ^ 2 - 2 * M * r + a ^ 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverse, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> rw [eS, eD] <;> ring

/-- What Hamilton's equations are made of: `x` is `t, r, θ, φ` and `p` the momentum along each. -/
noncomputable def energy (x p : Fin 4 → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, inverse M a (x 1) (x 2) i j * p i * p j

/-- The way of something that falls, or of light. -/
structure Falls (x p : ℝ → Fin 4 → ℝ) : Prop where
  /-- It is outside of the horizon or inside, but not on it, nor on the axis or the ring in the middle. -/
  off : ∀ s, D M a (x s 1) ≠ 0 ∧ S a (x s 1) (x s 2) ≠ 0 ∧ sin (x s 2) ≠ 0
  /-- Each place changes by how the energy changes with its momentum, -/
  goes : ∀ s i, HasDerivAt (fun s => x s i) (deriv (fun q => energy M a (x s) (Function.update (p s) i q)) (p s i)) s
  /-- and each momentum by how it changes with the place, the other way. -/
  pushed : ∀ s i, HasDerivAt (fun s => p s i) (-deriv (fun y => energy M a (Function.update (x s) i y) (p s)) (x s i)) s

/-- What Carter found: half of it is of how it is tilted, and half is not. -/
noncomputable def carter (x p : Fin 4 → ℝ) : ℝ :=
  p 2 ^ 2 + (p 3 / sin (x 2) + a * p 0 * sin (x 2)) ^ 2 - a ^ 2 * cos (x 2) ^ 2 * (2 * energy M a x p)

/-- What is of how far out it is, and what is of the tilt, come apart. This is all of the wonder. -/
theorem apart {x p : Fin 4 → ℝ} (hD : D M a (x 1) ≠ 0) (hS : S a (x 1) (x 2) ≠ 0) (hs : sin (x 2) ≠ 0) :
    energy M a x p = (D M a (x 1) * p 1 ^ 2 - ((x 1 ^ 2 + a ^ 2) * p 0 + a * p 3) ^ 2 / D M a (x 1)
      + (p 2 ^ 2 + (p 3 / sin (x 2) + a * p 0 * sin (x 2)) ^ 2)) / (2 * S a (x 1) (x 2)) := by
  have eD : D M a (x 1) = x 1 ^ 2 - 2 * M * x 1 + a ^ 2 := rfl
  simp [energy, inverse, Fin.sum_univ_four]
  field_simp
  rw [eD]
  ring

/-- `energy` with the two parts apart. `e` is the momentum along time, `P` outward, `q` along the tilt and `L` around the axis. -/
noncomputable def F (r θ e P q L : ℝ) : ℝ :=
  (D M a r * P ^ 2 - ((r ^ 2 + a ^ 2) * e + a * L) ^ 2 / D M a r + (q ^ 2 + (L / sin θ + a * e * sin θ) ^ 2)) / (2 * S a r θ)

noncomputable def Fr (r θ e P q L : ℝ) : ℝ :=
  ((2 * r - 2 * M) * P ^ 2 - (2 * ((r ^ 2 + a ^ 2) * e + a * L) * (2 * r * e) * D M a r
    - ((r ^ 2 + a ^ 2) * e + a * L) ^ 2 * (2 * r - 2 * M)) / D M a r ^ 2) / (2 * S a r θ) - F M a r θ e P q L * (2 * r) / S a r θ

noncomputable def Ft (r θ e P q L : ℝ) : ℝ :=
  (L / sin θ + a * e * sin θ) * (-(L * cos θ) / sin θ ^ 2 + a * e * cos θ) / S a r θ
    + F M a r θ e P q L * (2 * a ^ 2 * cos θ * sin θ) / S a r θ

/-- How `F` changes along any way at all. -/
theorem F_along {r θ P q : ℝ → ℝ} {r' θ' P' q' e L s : ℝ} (hr : HasDerivAt r r' s) (ht : HasDerivAt θ θ' s)
    (hP : HasDerivAt P P' s) (hq : HasDerivAt q q' s) (hD : D M a (r s) ≠ 0) (hS : S a (r s) (θ s) ≠ 0) (hs : sin (θ s) ≠ 0) :
    HasDerivAt (fun s => F M a (r s) (θ s) e (P s) (q s) L)
      (Fr M a (r s) (θ s) e (P s) (q s) L * r' + Ft M a (r s) (θ s) e (P s) (q s) L * θ'
        + D M a (r s) * P s / S a (r s) (θ s) * P' + q s / S a (r s) (θ s) * q') s := by
  have dD : HasDerivAt (fun s => D M a (r s)) ((2 * r s - 2 * M) * r') s := by
    refine (((hr.pow 2).sub (hr.const_mul (2 * M))).add_const (a ^ 2)).congr_deriv ?_
    push_cast; ring
  have dS : HasDerivAt (fun s => S a (r s) (θ s)) (2 * r s * r' - 2 * a ^ 2 * cos (θ s) * sin (θ s) * θ') s := by
    refine ((hr.pow 2).add ((ht.cos.pow 2).const_mul (a ^ 2))).congr_deriv ?_
    push_cast; ring
  have dU : HasDerivAt (fun s => (r s ^ 2 + a ^ 2) * e + a * L) (2 * r s * e * r') s := by
    refine ((((hr.pow 2).add_const (a ^ 2)).mul_const e).add_const (a * L)).congr_deriv ?_
    push_cast; ring
  have dW : HasDerivAt (fun s => L / sin (θ s) + a * e * sin (θ s))
      ((-(L * cos (θ s)) / sin (θ s) ^ 2 + a * e * cos (θ s)) * θ') s := by
    refine (((hasDerivAt_const s L).div ht.sin hs).add (ht.sin.const_mul (a * e))).congr_deriv ?_
    field_simp
    ring
  have h := (((dD.mul (hP.pow 2)).sub ((dU.pow 2).div dD hD)).add ((hq.pow 2).add (dW.pow 2))).div (dS.const_mul 2)
    (mul_ne_zero two_ne_zero hS)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  unfold Fr Ft F
  generalize D M a (r s) = d at *
  generalize S a (r s) (θ s) = w at *
  push_cast
  field_simp
  ring

theorem energy_is_F {x p : Fin 4 → ℝ} (hD : D M a (x 1) ≠ 0) (hS : S a (x 1) (x 2) ≠ 0) (hs : sin (x 2) ≠ 0) :
    energy M a x p = F M a (x 1) (x 2) (p 0) (p 1) (p 2) (p 3) := apart M a hD hS hs

section way
variable {M a} {x p : ℝ → Fin 4 → ℝ} (h : Falls M a x p)
include h

/-- Nothing about the hole changes with time or around its axis, so the momenta along these stay as they are. -/
theorem time_keeps (s t : ℝ) : p s 0 = p t 0 := by
  have h0 : ∀ s, HasDerivAt (fun s => p s 0) 0 s := fun s => by
    refine (h.pushed s 0).congr_deriv ?_
    simp [energy, Function.update]
  exact is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv) s t

theorem turn_keeps (s t : ℝ) : p s 3 = p t 3 := by
  have h0 : ∀ s, HasDerivAt (fun s => p s 3) 0 s := fun s => by
    refine (h.pushed s 3).congr_deriv ?_
    simp [energy, Function.update]
  exact is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv) s t

/-- Hamilton's equations, worked out. -/
theorem goes_out (s : ℝ) : HasDerivAt (fun s => x s 1) (D M a (x s 1) * p s 1 / S a (x s 1) (x s 2)) s := by
  obtain ⟨hD, hS, hs⟩ := h.off s
  refine (h.goes s 1).congr_deriv ?_
  have e : (fun q => energy M a (x s) (Function.update (p s) 1 q))
      = fun q => F M a (x s 1) (x s 2) (p s 0) q (p s 2) (p s 3) := by
    funext q; rw [energy_is_F M a hD hS hs]; simp [Function.update]
  rw [e]
  refine ((F_along M a (r := fun _ => x s 1) (θ := fun _ => x s 2) (P := fun q => q) (q := fun _ => p s 2)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id' _) (hasDerivAt_const _ _) hD hS hs).deriv).trans ?_
  ring

theorem goes_tilted (s : ℝ) : HasDerivAt (fun s => x s 2) (p s 2 / S a (x s 1) (x s 2)) s := by
  obtain ⟨hD, hS, hs⟩ := h.off s
  refine (h.goes s 2).congr_deriv ?_
  have e : (fun q => energy M a (x s) (Function.update (p s) 2 q))
      = fun q => F M a (x s 1) (x s 2) (p s 0) (p s 1) q (p s 3) := by
    funext q; rw [energy_is_F M a hD hS hs]; simp [Function.update]
  rw [e]
  refine ((F_along M a (r := fun _ => x s 1) (θ := fun _ => x s 2) (P := fun _ => p s 1) (q := fun q => q)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id' _) hD hS hs).deriv).trans ?_
  ring

theorem pushed_out (s : ℝ) :
    HasDerivAt (fun s => p s 1) (-Fr M a (x s 1) (x s 2) (p s 0) (p s 1) (p s 2) (p s 3)) s := by
  obtain ⟨hD, hS, hs⟩ := h.off s
  refine (h.pushed s 1).congr_deriv (congrArg _ ?_)
  have cD : ContinuousAt (fun y => D M a y) (x s 1) := by unfold D; fun_prop
  have cS : ContinuousAt (fun y => S a y (x s 2)) (x s 1) := by unfold S; fun_prop
  have e : (fun y => energy M a (Function.update (x s) 1 y) (p s))
      =ᶠ[nhds (x s 1)] fun y => F M a y (x s 2) (p s 0) (p s 1) (p s 2) (p s 3) := by
    filter_upwards [cD.eventually_ne hD, cS.eventually_ne hS] with y h1 h2
    rw [energy_is_F M a (by simpa using h1) (by simpa [Function.update] using h2) (by simpa [Function.update] using hs)]
    simp [Function.update]
  rw [e.deriv_eq]
  refine ((F_along M a (r := fun y => y) (θ := fun _ => x s 2) (P := fun _ => p s 1) (q := fun _ => p s 2)
    (hasDerivAt_id' _) (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _) hD hS hs).deriv).trans ?_
  ring

theorem pushed_tilted (s : ℝ) :
    HasDerivAt (fun s => p s 2) (-Ft M a (x s 1) (x s 2) (p s 0) (p s 1) (p s 2) (p s 3)) s := by
  obtain ⟨hD, hS, hs⟩ := h.off s
  refine (h.pushed s 2).congr_deriv (congrArg _ ?_)
  have cS : ContinuousAt (fun y => S a (x s 1) y) (x s 2) := by unfold S; fun_prop
  have e : (fun y => energy M a (Function.update (x s) 2 y) (p s))
      =ᶠ[nhds (x s 2)] fun y => F M a (x s 1) y (p s 0) (p s 1) (p s 2) (p s 3) := by
    filter_upwards [cS.eventually_ne hS, continuous_sin.continuousAt.eventually_ne hs] with y h1 h2
    rw [energy_is_F M a (by simpa [Function.update] using hD) (by simpa [Function.update] using h1) (by simpa using h2)]
    simp [Function.update]
  rw [e.deriv_eq]
  refine ((F_along M a (r := fun _ => x s 1) (θ := fun y => y) (P := fun _ => p s 1) (q := fun _ => p s 2)
    (hasDerivAt_const _ _) (hasDerivAt_id' _) (hasDerivAt_const _ _) (hasDerivAt_const _ _) hD hS hs).deriv).trans ?_
  ring

theorem energy_along (t s : ℝ) :
    energy M a (x s) (p s) = F M a (x s 1) (x s 2) (p t 0) (p s 1) (p s 2) (p t 3) := by
  obtain ⟨hD, hS, hs⟩ := h.off s
  rw [energy_is_F M a hD hS hs, time_keeps h s t, turn_keeps h s t]

/-- What it weighs stays: nothing for light, and `-1/2` for each kilogram of all else. -/
theorem energy_keeps (s t : ℝ) : energy M a (x s) (p s) = energy M a (x t) (p t) := by
  have h0 : ∀ s, HasDerivAt (fun s => energy M a (x s) (p s)) 0 s := fun s => by
    obtain ⟨hD, hS, hs⟩ := h.off s
    rw [funext (energy_along h s)]
    refine (F_along M a (goes_out h s) (goes_tilted h s) (pushed_out h s) (pushed_tilted h s) hD hS hs).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv) s t

/-- Carter's number stays what it was along every way of light, and of all that falls. -/
theorem carter_keeps (s t : ℝ) : carter M a (x s) (p s) = carter M a (x t) (p t) := by
  have h0 : ∀ s, HasDerivAt (fun s => carter M a (x s) (p s)) 0 s := fun s => by
    obtain ⟨hD, hS, hs⟩ := h.off s
    have e : (fun u => carter M a (x u) (p u)) = fun u => p u 2 ^ 2 + (p s 3 / sin (x u 2) + a * p s 0 * sin (x u 2)) ^ 2
        - a ^ 2 * cos (x u 2) ^ 2 * (2 * energy M a (x s) (p s)) := by
      funext u
      rw [carter, energy_keeps h u s, time_keeps h u s, turn_keeps h u s]
    rw [e]
    have ht := goes_tilted h s
    have dW : HasDerivAt (fun u => p s 3 / sin (x u 2) + a * p s 0 * sin (x u 2))
        ((-(p s 3 * cos (x s 2)) / sin (x s 2) ^ 2 + a * p s 0 * cos (x s 2)) * (p s 2 / S a (x s 1) (x s 2))) s := by
      refine (((hasDerivAt_const s (p s 3)).div ht.sin hs).add (ht.sin.const_mul (a * p s 0))).congr_deriv ?_
      field_simp
      ring
    refine ((((pushed_tilted h s).pow 2).add (dW.pow 2)).sub
      (((ht.cos.pow 2).const_mul (a ^ 2)).mul_const (2 * energy M a (x s) (p s)))).congr_deriv ?_
    rw [energy_is_F M a hD hS hs]
    unfold Ft
    generalize F M a (x s 1) (x s 2) (p s 0) (p s 1) (p s 2) (p s 3) = f
    push_cast
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv) s t

end way

end BlackHole.Kerr
