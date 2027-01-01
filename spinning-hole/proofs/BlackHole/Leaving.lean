import BlackHole.EveryTurning
import BlackHole.Round

/-!
The rings of a hole that turns, for light that leaves the plane of its gas. Such light goes up and down as it goes round, and keeps two numbers: `l`, how
much it turns with the hole, and Carter's, `q`. It is told by Mino's time, in which how far out it is goes by itself (`push` in `Round.lean`), and so does
how far up (`tilt`): it swings through the plane of the gas again and again, each swing as long as the one before (`swing`, `nods`).

Light with the numbers `l` and `q` can stay at `r₀` (`Goes`). Light with the same `l` and more `q` comes in from far away, turns back a little outside of
`r₀`, and goes out again; in the picture that is all of the light straight above a point of the edge of the dark. For each swing more it passes
`e ^ (-swing √κ)` times as far from the edge (`rings_leaving`), with `κ` for how sharp the balance is at `r₀` (`tight`). Round a hole that does not turn
that is `e ^ -π` (`rings_still`), as in `Again.lean`.

Nothing is taken for granted. That light goes by `push` and `tilt` is Carter's finding of 1968; here the proofs begin. The number itself has been known since
2020 (Johnson and others, `γ` there).
-/

namespace BlackHole.Leaving

open Real Set Filter Topology MeasureTheory intervalIntegral BlackHole.Round

/-- Carter's number of light that turns back at `ρ`. -/
noncomputable def carter (M a l ρ : ℝ) : ℝ := (ρ ^ 2 + a ^ 2 - a * l) ^ 2 / (ρ ^ 2 - 2 * M * ρ + a ^ 2) - (l - a) ^ 2

/-- How sharp the balance is of light that stays at `r₀`. -/
noncomputable def tight (M a l r₀ : ℝ) : ℝ := 2 * (r₀ ^ 2 + a ^ 2 - a * l) + 4 * r₀ ^ 2 - (carter M a l r₀ + (l - a) ^ 2)

/-- Light that turns with the hole as `l` says can go round it at `r₀`, up and down through the plane of its gas. -/
structure Goes (M a l r₀ : ℝ) : Prop where
  M_pos : 0 < M
  turns : a ^ 2 ≤ M ^ 2
  out : M < r₀
  outside : 0 < r₀ ^ 2 - 2 * M * r₀ + a ^ 2
  stays : (r₀ ^ 2 + a ^ 2 - a * l) * (r₀ - M) = 2 * r₀ * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2)
  leaves : 0 < carter M a l r₀

/-- What is left under the root when the way back is taken out. -/
noncomputable def under (M a l r₀ z w : ℝ) : ℝ :=
  4 * (r₀ + z) * ((r₀ + z) ^ 2 + a ^ 2 - a * l) - 2 * (r₀ + z - M) * (carter M a l (r₀ + z) + (l - a) ^ 2) +
    (2 * ((r₀ + z) ^ 2 + a ^ 2 - a * l) + 4 * (r₀ + z) ^ 2 - (carter M a l (r₀ + z) + (l - a) ^ 2)) * w + 4 * (r₀ + z) * w ^ 2 + w ^ 3

theorem push_is {M a l r₀ z : ℝ} (h : (r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2 ≠ 0) (w : ℝ) :
    push M a l (carter M a l (r₀ + z)) (r₀ + z + w) = w * under M a l r₀ z w := by
  have k : (carter M a l (r₀ + z) + (l - a) ^ 2) * ((r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2) = ((r₀ + z) ^ 2 + a ^ 2 - a * l) ^ 2 := by
    unfold carter
    rw [sub_add_cancel]
    exact div_mul_cancel₀ _ h
  unfold push under
  generalize carter M a l (r₀ + z) = q at *
  linear_combination -k

/-- The Mino time of light from where it turns back, `z` outside of `r₀`, out to `r₀ + X`, with how far out it is as `r₀ + z + y²`. -/
noncomputable def leg (M a l r₀ X z : ℝ) : ℝ := ∫ y in (0 : ℝ)..√(X - z), 2 * y / √(push M a l (carter M a l (r₀ + z)) (r₀ + z + y ^ 2))

theorem leg_eq {M a l r₀ X z : ℝ} (h : (r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2 ≠ 0) :
    half (under M a l r₀) (fun _ _ => 1) z √(X - z) = leg M a l r₀ X z := by
  unfold half leg
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy => ?_)
  rw [uIoc_of_le (sqrt_nonneg _)] at hy
  have y0 : 0 < y := hy.1
  rw [push_is h, sqrt_mul (sq_nonneg y), sqrt_sq y0.le, show 2 * y = y * (2 * 1) by ring, mul_div_mul_left _ _ y0.ne']

theorem shape {r v A K D κ e D₁ z : ℝ} (h1 : K * D = A ^ 2) (h2 : 4 * r * A = 2 * v * K) (h3 : κ = 2 * A + 4 * r ^ 2 - K)
    (h4 : (K + e) * D₁ = (A + 2 * r * z + z ^ 2) ^ 2) (h5 : D₁ = D + 2 * v * z + z ^ 2) :
    e * D₁ = z ^ 2 * (κ + 4 * r * z + z ^ 2) := by
  rw [h3]
  linear_combination h4 - K * h5 - h1 + z * h2

section
variable {M a l r₀ : ℝ} (P : Goes M a l r₀)
include P

theorem Goes.r_pos : 0 < r₀ := P.M_pos.trans P.out

theorem Goes.room {z : ℝ} (hz : 0 ≤ z) : r₀ ^ 2 - 2 * M * r₀ + a ^ 2 ≤ (r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2 := by
  have : 0 ≤ z * (2 * (r₀ - M) + z) := mul_nonneg hz (by linarith [P.out])
  linarith

theorem Goes.held : (carter M a l r₀ + (l - a) ^ 2) * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2) = (r₀ ^ 2 + a ^ 2 - a * l) ^ 2 := by
  unfold carter
  rw [sub_add_cancel]
  exact div_mul_cancel₀ _ P.outside.ne'

theorem Goes.balance : 4 * r₀ * (r₀ ^ 2 + a ^ 2 - a * l) = 2 * (r₀ - M) * (carter M a l r₀ + (l - a) ^ 2) := by
  refine mul_right_cancel₀ P.outside.ne' ?_
  linear_combination -2 * (r₀ ^ 2 + a ^ 2 - a * l) * P.stays - 2 * (r₀ - M) * P.held

/-- In the numbers of the hole alone. -/
theorem Goes.tight_is : tight M a l r₀ = 4 * r₀ ^ 2 * (1 - M * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2) / (r₀ * (r₀ - M) ^ 2)) := by
  have v0 : 0 < r₀ - M := sub_pos.mpr P.out
  have r0 := P.r_pos
  have s := P.stays
  have b := P.balance
  unfold tight
  generalize carter M a l r₀ + (l - a) ^ 2 = K at *
  generalize r₀ ^ 2 + a ^ 2 - a * l = A at *
  generalize r₀ ^ 2 - 2 * M * r₀ + a ^ 2 = D at *
  have eA : A = 2 * r₀ * D / (r₀ - M) := by rw [eq_div_iff v0.ne']; exact s
  have eK : K = 2 * r₀ * A / (r₀ - M) := by rw [eq_div_iff v0.ne']; linarith
  rw [eK, eA]
  field_simp
  ring

/-- Light can not stay there: what holds it is balanced as a pencil on its tip. -/
theorem Goes.tight_pos : 0 < tight M a l r₀ := by
  have v0 : 0 < r₀ - M := sub_pos.mpr P.out
  have r0 := P.r_pos
  rw [P.tight_is]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rw [div_lt_one (by positivity)]
  have h : 0 < (r₀ - M) ^ 3 := by positivity
  have k : 0 ≤ M * (M ^ 2 - a ^ 2) := mul_nonneg P.M_pos.le (by linarith [P.turns])
  linarith [show r₀ * (r₀ - M) ^ 2 - M * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2) = (r₀ - M) ^ 3 + M * (M ^ 2 - a ^ 2) by ring]

/-- How much more of Carter's number light has that turns back `z` further out. -/
theorem Goes.more {z : ℝ} (hz : 0 ≤ z) : carter M a l (r₀ + z) - carter M a l r₀ =
    z ^ 2 * ((tight M a l r₀ + 4 * r₀ * z + z ^ 2) / ((r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2)) := by
  have d0 : 0 < (r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2 := P.outside.trans_le (P.room hz)
  rw [← mul_div_assoc, eq_div_iff d0.ne']
  refine shape (v := r₀ - M) (z := z) P.held P.balance rfl ?_ (by ring)
  rw [show carter M a l r₀ + (l - a) ^ 2 + (carter M a l (r₀ + z) - carter M a l r₀) = carter M a l (r₀ + z) + (l - a) ^ 2 by ring]
  unfold carter
  rw [sub_add_cancel, div_mul_cancel₀ _ d0.ne']
  ring

theorem Goes.carter_at {z : ℝ} (hz : 0 ≤ z) : ContinuousAt (fun z => carter M a l (r₀ + z)) z := by
  have d0 := (P.outside.trans_le (P.room hz)).ne'
  unfold carter
  fun_prop (disch := assumption)

theorem Goes.more_le : ∃ B, 0 < B ∧ ∀ z, 0 ≤ z → z ≤ 1 → 0 ≤ carter M a l (r₀ + z) - carter M a l r₀ ∧
    carter M a l (r₀ + z) - carter M a l r₀ ≤ B * z ^ 2 := by
  have k0 := P.tight_pos
  have r0 := P.r_pos
  have d0 := P.outside
  refine ⟨(tight M a l r₀ + 4 * r₀ + 1) / (r₀ ^ 2 - 2 * M * r₀ + a ^ 2), by positivity, fun z hz hz1 => ?_⟩
  have d1 := P.room hz
  have d2 := d0.trans_le d1
  rw [P.more hz]
  refine ⟨by positivity, ?_⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) ?_ d0 d1) (sq_nonneg z)
  have : z ^ 2 ≤ 1 := pow_le_one₀ hz hz1
  have : 4 * r₀ * z ≤ 4 * r₀ * 1 := by gcongr
  linarith

theorem Goes.close {T : ℝ} (hT : 0 < T) : ∃ C lo z₁, Close (under M a l r₀) (fun _ _ => 1) T (tight M a l r₀) 1 C lo z₁ := by
  have k0 := P.tight_pos
  have r0 := P.r_pos
  have v0 : 0 < r₀ - M := sub_pos.mpr P.out
  obtain ⟨B, B0, hB⟩ := P.more_le
  have bal := P.balance
  have form : ∀ z w, under M a l r₀ z w = tight M a l r₀ * (2 * z + w) +
      (12 * r₀ * z ^ 2 + 4 * z ^ 3 + (12 * r₀ * z + 6 * z ^ 2) * w + 4 * (r₀ + z) * w ^ 2 + w ^ 3) -
      (2 * (r₀ - M + z) * (carter M a l (r₀ + z) - carter M a l r₀) + (carter M a l (r₀ + z) - carter M a l r₀) * w) := fun z w => by
    unfold under tight
    linear_combination bal
  generalize tight M a l r₀ = κ at *
  have N0 : 0 < 2 * (r₀ - M + 1) * B + B := by positivity
  refine ⟨12 * r₀ + 4 + (12 * r₀ + 6) + 4 * (r₀ + 1) + T + (2 * (r₀ - M + 1) * B + B * T), κ / 2,
    min 1 (κ / (2 * (2 * (r₀ - M + 1) * B + B))), by positivity, by positivity, by linarith, by positivity, hT, fun z w hz hz1 hw hzw => ?_,
    fun z => by unfold under; fun_prop, fun _ => measurable_const, fun w hw _ => ⟨?_, ?_, continuousAt_const⟩⟩
  · have z1 : z ≤ 1 := hz1.trans (min_le_left _ _)
    have z2 : z * (2 * (r₀ - M + 1) * B + B) ≤ κ / 2 := by
      have := hz1.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨e0, e1⟩ := hB z hz.le z1
    rw [form]
    generalize carter M a l (r₀ + z) - carter M a l r₀ = e at *
    have wT : w ≤ T := by linarith
    obtain ⟨G, hG⟩ : ∃ G, G = 2 * z + w := ⟨_, rfl⟩
    have zz : z ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hz.le (by linarith) 2
    have ww : w ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hw.le (by linarith) 2
    have zw : z * w ≤ G ^ 2 := by rw [sq]; exact mul_le_mul (by linarith) (by linarith) hw.le (by linarith)
    have t1 : z ^ 3 ≤ G ^ 2 := by
      have : z ^ 2 * z ≤ z ^ 2 * 1 := by gcongr
      linarith [show z ^ 3 = z ^ 2 * z by ring]
    have t2 : z ^ 2 * w ≤ G ^ 2 := by
      have : z * w * z ≤ z * w * 1 := by gcongr
      linarith [show z ^ 2 * w = z * w * z by ring]
    have t3 : z * w ^ 2 ≤ G ^ 2 := by
      have : w ^ 2 * z ≤ w ^ 2 * 1 := by gcongr
      linarith
    have t4 : w ^ 3 ≤ T * G ^ 2 := by
      have : w * w ^ 2 ≤ T * G ^ 2 := by gcongr
      linarith [show w ^ 3 = w * w ^ 2 by ring]
    have p0 : 0 ≤ 12 * r₀ * z ^ 2 + 4 * z ^ 3 + (12 * r₀ * z + 6 * z ^ 2) * w + 4 * (r₀ + z) * w ^ 2 + w ^ 3 := by positivity
    have n0 : 0 ≤ 2 * (r₀ - M + z) * e + e * w := by positivity
    have p1 : 12 * r₀ * z ^ 2 + 4 * z ^ 3 + (12 * r₀ * z + 6 * z ^ 2) * w + 4 * (r₀ + z) * w ^ 2 + w ^ 3 ≤
        (12 * r₀ + 4 + (12 * r₀ + 6) + 4 * (r₀ + 1) + T) * G ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_left zz r0.le
      have a2 := mul_le_mul_of_nonneg_left zw r0.le
      have a3 := mul_le_mul_of_nonneg_left ww r0.le
      linarith
    have nz : 2 * (r₀ - M + z) * e + e * w ≤ 2 * (r₀ - M + 1) * (B * z ^ 2) + B * z ^ 2 * w := by gcongr
    have n1 : 2 * (r₀ - M + z) * e + e * w ≤ (2 * (r₀ - M + 1) * B + B * T) * G ^ 2 := by
      have a1 : 2 * (r₀ - M + 1) * B * z ^ 2 ≤ 2 * (r₀ - M + 1) * B * G ^ 2 := by gcongr
      have a2 : B * z ^ 2 * w ≤ B * G ^ 2 * T := by gcongr
      linarith
    refine ⟨?_, ?_, by simp only [sub_self, abs_zero]; positivity⟩
    · rw [← hG, abs_le]
      have : 0 ≤ G ^ 2 := sq_nonneg _
      constructor <;> linarith
    · have a1 : z * (z * (2 * (r₀ - M + 1) * B + B)) ≤ z * (κ / 2) := by gcongr
      have a2 : w * (z * (2 * (r₀ - M + 1) * B + B)) ≤ w * (κ / 2) := by gcongr
      have a3 : 0 ≤ z * (z * B) := by positivity
      have a4 : 0 ≤ w * (z * (2 * (r₀ - M + 1) * B)) := by positivity
      have a5 : B * z ^ 2 * w ≤ B * z * w := by
        have : z ^ 2 ≤ z := by rw [sq]; exact mul_le_of_le_one_left hz.le z1
        gcongr
      have a6 : 0 ≤ κ * z := by positivity
      linarith
  · rw [form]
    simp only [add_zero, sub_self]
    have : 0 < κ * w := by positivity
    have : 0 < r₀ * w ^ 2 := by positivity
    have : 0 < w ^ 3 := by positivity
    linarith
  · have c := P.carter_at le_rfl
    unfold under
    fun_prop

theorem Goes.leg_grows {X : ℝ} (hX : 0 < X) : ∃ A, Tendsto (fun z => leg M a l r₀ X z + 1 / √(tight M a l r₀) * log z) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨C, lo, z₁, h⟩ := P.close (T := X + 1) (by linarith)
  obtain ⟨A, hA⟩ := h.leg hX (by linarith)
  refine ⟨A, hA.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [leg_eq (P.outside.trans_le (P.room (le_of_lt hz))).ne']

theorem Goes.leg_continuous {X : ℝ} (hX : 0 < X) : ∃ δ, 0 < δ ∧ ∀ z, 0 < z → z < δ → ContinuousAt (leg M a l r₀ X) z := by
  obtain ⟨C, lo, z₁, h⟩ := P.close (T := X + 1) (by linarith)
  refine ⟨min z₁ X, lt_min h.z_pos hX, fun z hz hz1 => ?_⟩
  obtain ⟨a1, a2⟩ := lt_min_iff.mp hz1
  have c := h.half_continuous (X := X) (by linarith) hz a1 a2 (fun w _ _ => ?_) fun w _ _ => continuousAt_const
  · refine c.congr ?_
    filter_upwards [lt_mem_nhds hz] with y hy
    exact leg_eq (P.outside.trans_le (P.room hy.le)).ne'
  · have cA := P.carter_at hz.le
    have cB : ContinuousAt (fun x : ℝ × ℝ => carter M a l (r₀ + x.1)) (z, w) :=
      ContinuousAt.comp (g := fun z : ℝ => carter M a l (r₀ + z)) (f := Prod.fst) cA continuousAt_fst
    unfold under
    fun_prop

end

/-! ### Up and down -/

/-- How fast light swings, squared, as it goes through the plane of the gas. -/
noncomputable def stiff (a l q : ℝ) : ℝ := (q + l ^ 2 - a ^ 2 + √((q + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * q)) / 2

/-- How much faster it is, squared, at the top of a swing. -/
noncomputable def soft (a l q : ℝ) : ℝ := a ^ 2 * q / stiff a l q

/-- The Mino time from the plane of the gas to where the swing is at `x`, with half a turn of `x` for a swing. -/
noncomputable def upto (a l q x : ℝ) : ℝ := ∫ φ in (0 : ℝ)..x, 1 / √(stiff a l q + soft a l q * sin φ ^ 2)

/-- The Mino time of a whole swing, from one way through the plane of the gas to the next. -/
noncomputable def swing (a l q : ℝ) : ℝ := upto a l q π

/-- That from the plane of the gas to an eye that looks from the angle `θ` with the axis that the hole turns about, with `c` for `cos θ`. Light has to come
that far up, `c² < q / stiff`. -/
noncomputable def upto_eye (a l q c : ℝ) : ℝ := upto a l q (arcsin (c * √(stiff a l q / q)))

theorem under_pos {a l q : ℝ} (hq : 0 < q) : 0 < (q + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * q := by
  rcases eq_or_ne a 0 with h | h
  · subst h
    have : 0 < q + l ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, zero_mul, add_zero]
    positivity
  · positivity

theorem stiff_eq {a l q : ℝ} (hq : 0 < q) : stiff a l q ^ 2 = (q + l ^ 2 - a ^ 2) * stiff a l q + a ^ 2 * q := by
  have s := sq_sqrt (under_pos (a := a) (l := l) hq).le
  unfold stiff
  linear_combination s / 4

theorem stiff_pos {a l q : ℝ} (hq : 0 < q) : 0 < stiff a l q := by
  have n : 0 ≤ stiff a l q := by
    have : |q + l ^ 2 - a ^ 2| ≤ √((q + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * q) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by have : 0 ≤ 4 * a ^ 2 * q := by positivity
                             linarith)
    unfold stiff
    linarith [neg_abs_le (q + l ^ 2 - a ^ 2)]
  refine lt_of_le_of_ne n fun h => ?_
  have e := stiff_eq (a := a) (l := l) hq
  rw [← h] at e
  have a0 : a ^ 2 = 0 := by
    have : a ^ 2 * q = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hq.ne'
  have p : 0 < q + l ^ 2 := by positivity
  unfold stiff at h
  have : 0 ≤ √((q + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * q) := sqrt_nonneg _
  linarith

theorem soft_nonneg {a l q : ℝ} (hq : 0 < q) : 0 ≤ soft a l q := by
  have := stiff_pos (a := a) (l := l) hq
  unfold soft
  positivity

/-- Light that swings like that does go up and down as Carter's number says: with `cos θ` as `√(q / stiff) sin φ`, the square of how fast that changes is
`sin² θ` times `tilt`. -/
theorem nods {a l q t : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (h : HasDerivAt φ √(stiff a l q + soft a l q * sin (φ t) ^ 2) t) :
    ∃ v, HasDerivAt (fun t => √(q / stiff a l q) * sin (φ t)) v t ∧ ∀ θ, sin θ ≠ 0 → cos θ = √(q / stiff a l q) * sin (φ t) →
      v ^ 2 = sin θ ^ 2 * tilt a l q θ := by
  have b0 := stiff_pos (a := a) (l := l) hq
  have s0 := soft_nonneg (a := a) (l := l) hq
  have e := stiff_eq (a := a) (l := l) hq
  refine ⟨_, h.sin.const_mul _, fun θ hθ hc => ?_⟩
  have w := sq_sqrt (by positivity : 0 ≤ stiff a l q + soft a l q * sin (φ t) ^ 2)
  have g := sq_sqrt (by positivity : 0 ≤ q / stiff a l q)
  have c2 : cos θ ^ 2 = q / stiff a l q * sin (φ t) ^ 2 := by rw [hc, mul_pow, g]
  have t1 : sin θ ^ 2 * tilt a l q θ = q * (1 - cos θ ^ 2) + cos θ ^ 2 * (a ^ 2 * (1 - cos θ ^ 2) - l ^ 2) := by
    rw [← sin_sq θ]
    unfold tilt
    field_simp
  rw [t1, c2, mul_pow, mul_pow, g, w, cos_sq' (φ t)]
  unfold soft
  generalize stiff a l q = b at *
  generalize sin (φ t) ^ 2 = s
  obtain ⟨x, hx⟩ : ∃ x, x = q / b := ⟨_, rfl⟩
  have hx' : q = x * b := by rw [hx]; exact (div_mul_cancel₀ _ b0.ne').symm
  have e' : b = x * b + l ^ 2 - a ^ 2 + a ^ 2 * x := mul_right_cancel₀ b0.ne' (by rw [hx'] at e; linear_combination e)
  rw [mul_div_assoc, ← hx, hx']
  linear_combination (-(x * s)) * e'

/-- As `upto`, for any two numbers, and kept from being endless. -/
noncomputable def sum (m : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := ∫ φ in (0 : ℝ)..x.2.2, 1 / √(max m (x.1 + x.2.1 * sin φ ^ 2))

theorem sum_continuous {m : ℝ} (hm : 0 < m) : Continuous (sum m) := by
  unfold sum
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : ℝ × ℝ × ℝ) φ => 1 / √(max m (x.1 + x.2.1 * sin φ ^ 2))) ?_ (continuous_snd.comp continuous_snd)
  refine continuous_const.div (by fun_prop) fun x => (sqrt_pos.mpr (hm.trans_le (le_max_left _ _))).ne'

theorem smooth {a l q : ℝ} (hq : 0 < q) : DifferentiableAt ℝ (stiff a l) q ∧ DifferentiableAt ℝ (soft a l) q := by
  have u := (under_pos (a := a) (l := l) hq).ne'
  have b := (stiff_pos (a := a) (l := l) hq).ne'
  have d : DifferentiableAt ℝ (stiff a l) q := by
    unfold stiff
    have i : DifferentiableAt ℝ (fun q : ℝ => (q + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * q) q := by fun_prop
    exact ((by fun_prop : DifferentiableAt ℝ (fun q : ℝ => q + l ^ 2 - a ^ 2) q).add (i.sqrt u)).div_const 2
  refine ⟨d, ?_⟩
  unfold soft
  exact (by fun_prop : DifferentiableAt ℝ (fun q : ℝ => a ^ 2 * q) q).div d b

theorem upto_continuous {a l q : ℝ} (hq : 0 < q) {x : ℝ → ℝ} (hx : ContinuousAt x q) : ContinuousAt (fun q => upto a l q (x q)) q := by
  obtain ⟨d1, d2⟩ := smooth (a := a) (l := l) hq
  have b0 := stiff_pos (a := a) (l := l) hq
  have m0 : 0 < stiff a l q / 2 := by positivity
  have c := (sum_continuous m0).continuousAt.comp (d1.continuousAt.prodMk (d2.continuousAt.prodMk hx))
  refine c.congr ?_
  filter_upwards [lt_mem_nhds hq, d1.continuousAt.eventually (lt_mem_nhds (by linarith : stiff a l q / 2 < stiff a l q))] with p hp h
  have s0 := soft_nonneg (a := a) (l := l) hp
  unfold sum upto
  refine intervalIntegral.integral_congr fun φ _ => ?_
  have : 0 ≤ soft a l p * sin φ ^ 2 := by positivity
  simp only
  rw [max_eq_right (by linarith)]

theorem swing_continuous {a l q : ℝ} (hq : 0 < q) : ContinuousAt (swing a l) q := upto_continuous hq continuousAt_const

theorem eye_continuous {a l q : ℝ} (hq : 0 < q) (c : ℝ) : ContinuousAt (fun q => upto_eye a l q c) q := by
  refine upto_continuous hq (continuous_arcsin.continuousAt.comp ?_)
  have := (smooth (a := a) (l := l) hq).1.continuousAt
  exact continuousAt_const.mul ((this.div continuousAt_id hq.ne').sqrt)

theorem along {a l q : ℝ} (hq : 0 < q) : Continuous fun φ : ℝ => 1 / √(stiff a l q + soft a l q * sin φ ^ 2) := by
  have b := stiff_pos (a := a) (l := l) hq
  have s := soft_nonneg (a := a) (l := l) hq
  exact continuous_const.div (by fun_prop) fun φ => (sqrt_pos.mpr (by positivity)).ne'

theorem swing_pos {a l q : ℝ} (hq : 0 < q) : 0 < swing a l q := by
  have b := stiff_pos (a := a) (l := l) hq
  have s := soft_nonneg (a := a) (l := l) hq
  unfold swing upto
  exact intervalIntegral.intervalIntegral_pos_of_pos ((along hq).intervalIntegrable _ _) (fun φ => by positivity) pi_pos

/-- A swing gets no longer or shorter than by as much as Carter's number changes. -/
theorem swing_near {a l q : ℝ} (hq : 0 < q) : ∃ K, 0 ≤ K ∧ ∀ᶠ p in 𝓝 q, |swing a l p - swing a l q| ≤ K * |p - q| := by
  obtain ⟨d1, d2⟩ := smooth (a := a) (l := l) hq
  have b0 := stiff_pos (a := a) (l := l) hq
  obtain ⟨C, C0, hC⟩ := d1.isBigO_sub.exists_nonneg
  obtain ⟨D, D0, hD⟩ := d2.isBigO_sub.exists_nonneg
  obtain ⟨s, hs⟩ : ∃ s, s = √(stiff a l q / 2) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr (by positivity)
  have s2 : s ^ 2 = stiff a l q / 2 := by rw [hs]; exact sq_sqrt (by positivity)
  refine ⟨(C + D) / (2 * s ^ 3) * π, by positivity, ?_⟩
  filter_upwards [lt_mem_nhds hq, d1.continuousAt.eventually (lt_mem_nhds (by linarith : stiff a l q / 2 < stiff a l q)), hC.bound, hD.bound]
    with p hp h c1 c2
  simp only [norm_eq_abs] at c1 c2
  have sp := soft_nonneg (a := a) (l := l) hp
  have sq := soft_nonneg (a := a) (l := l) hq
  unfold swing upto
  rw [← intervalIntegral.integral_sub ((along hp).intervalIntegrable _ _) ((along hq).intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := (C + D) / (2 * s ^ 3) * |p - q|)
    (f := fun φ => 1 / √(stiff a l p + soft a l p * sin φ ^ 2) - 1 / √(stiff a l q + soft a l q * sin φ ^ 2)) fun φ _ => ?_
  · rw [norm_eq_abs, sub_zero, abs_of_pos pi_pos] at this
    refine this.trans (le_of_eq (by ring))
  · have n0 : 0 ≤ sin φ ^ 2 := sq_nonneg _
    have n1 : sin φ ^ 2 ≤ 1 := sin_sq_le_one φ
    have r := roots_near (a := stiff a l p + soft a l p * sin φ ^ 2) (b := stiff a l q + soft a l q * sin φ ^ 2) s0
      (by have : 0 ≤ soft a l p * sin φ ^ 2 := by positivity
          linarith) (by have : 0 ≤ soft a l q * sin φ ^ 2 := by positivity
                        linarith)
    have e : 1 / √(stiff a l p + soft a l p * sin φ ^ 2) - 1 / √(stiff a l q + soft a l q * sin φ ^ 2) =
        (2 / √(stiff a l p + soft a l p * sin φ ^ 2) - 2 / √(stiff a l q + soft a l q * sin φ ^ 2)) / 2 := by ring
    have t : |stiff a l p + soft a l p * sin φ ^ 2 - (stiff a l q + soft a l q * sin φ ^ 2)| ≤ (C + D) * |p - q| := by
      rw [show stiff a l p + soft a l p * sin φ ^ 2 - (stiff a l q + soft a l q * sin φ ^ 2) =
        (stiff a l p - stiff a l q) + (soft a l p - soft a l q) * sin φ ^ 2 by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg n0]
      have : |soft a l p - soft a l q| * sin φ ^ 2 ≤ |soft a l p - soft a l q| * 1 := by gcongr
      linarith
    rw [norm_eq_abs, e, abs_div, abs_two]
    calc |2 / √(stiff a l p + soft a l p * sin φ ^ 2) - 2 / √(stiff a l q + soft a l q * sin φ ^ 2)| / 2 ≤ (C + D) * |p - q| / s ^ 3 / 2 := by
          gcongr
          exact r.trans (by gcongr)
      _ = (C + D) / (2 * s ^ 3) * |p - q| := by field_simp

/-! ### Both together -/

/-- How many swings fit into the way of light from `r₀ + X` in, back out a little outside of `r₀`, and out to `r₀ + Y`, after it came through the plane of
the gas for the first time. -/
noncomputable def swings (M a l r₀ X Y c z : ℝ) : ℝ :=
  (leg M a l r₀ X z + leg M a l r₀ Y z - upto_eye a l (carter M a l (r₀ + z)) c) / swing a l (carter M a l (r₀ + z))

section
variable {M a l r₀ : ℝ} (P : Goes M a l r₀)
include P

theorem Goes.carter_pos {z : ℝ} (hz : 0 ≤ z) : 0 < carter M a l (r₀ + z) := by
  have k0 := P.tight_pos
  have r0 := P.r_pos
  have d0 := P.outside.trans_le (P.room hz)
  have := P.more hz
  have : 0 ≤ z ^ 2 * ((tight M a l r₀ + 4 * r₀ * z + z ^ 2) / ((r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2)) := by positivity
  linarith [P.leaves]

theorem Goes.swings_continuous {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (c : ℝ) :
    ∃ δ, 0 < δ ∧ δ < X ∧ δ < Y ∧ ContinuousOn (swings M a l r₀ X Y c) (Ioc 0 δ) := by
  obtain ⟨δ₁, d1, h1⟩ := P.leg_continuous hX
  obtain ⟨δ₂, d2, h2⟩ := P.leg_continuous hY
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ, 0 < δ ∧ δ < min (min δ₁ δ₂) (min X Y) := exists_between (lt_min (lt_min d1 d2) (lt_min hX hY))
  obtain ⟨e1, e2⟩ := lt_min_iff.mp hδ
  obtain ⟨e3, e4⟩ := lt_min_iff.mp e1
  obtain ⟨e5, e6⟩ := lt_min_iff.mp e2
  refine ⟨δ, δ0, e5, e6, fun z hz => ContinuousAt.continuousWithinAt ?_⟩
  have q0 := P.carter_pos hz.1.le
  have cq := P.carter_at hz.1.le
  have a1 : ContinuousAt (fun z => upto_eye a l (carter M a l (r₀ + z)) c) z :=
    ContinuousAt.comp (g := fun q => upto_eye a l q c) (f := fun z => carter M a l (r₀ + z)) (eye_continuous q0 c) cq
  have a2 : ContinuousAt (fun z => swing a l (carter M a l (r₀ + z))) z :=
    ContinuousAt.comp (g := swing a l) (f := fun z => carter M a l (r₀ + z)) (swing_continuous q0) cq
  exact (((h1 z hz.1 (hz.2.trans_lt e3)).add (h2 z hz.1 (hz.2.trans_lt e4))).sub a1).div a2 (swing_pos q0).ne'

/-- How many there are grows with the logarithm of how near to `r₀` the light comes. -/
theorem Goes.swings_grow {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (c : ℝ) :
    ∃ A, Tendsto (fun z => swings M a l r₀ X Y c z + 2 / (√(tight M a l r₀) * swing a l (carter M a l r₀)) * log z) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨A, hA⟩ := P.leg_grows hX
  obtain ⟨B, hB⟩ := P.leg_grows hY
  obtain ⟨K, K0, hK⟩ := swing_near (a := a) (l := l) P.leaves
  obtain ⟨C, C0, hC⟩ := P.more_le
  have t0 := sqrt_pos.mpr P.tight_pos
  have s0 := swing_pos (a := a) (l := l) P.leaves
  have cq : Tendsto (fun z => carter M a l (r₀ + z)) (𝓝[>] 0) (𝓝 (carter M a l r₀)) := by
    have := (P.carter_at le_rfl).tendsto
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have cs := (swing_continuous (a := a) (l := l) P.leaves).tendsto.comp cq
  have ce := (eye_continuous (a := a) (l := l) P.leaves c).tendsto.comp cq
  generalize √(tight M a l r₀) = t at *
  -- The swings change with where the light turns back, but by so little that it does not show.
  have small : Tendsto (fun z => log z * (swing a l (carter M a l (r₀ + z)) - swing a l (carter M a l r₀))) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun z : ℝ => K * C * |z * log z|) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).abs.const_mul (K * C)
      simpa using this
    refine squeeze_zero_norm' ?_ b
    filter_upwards [cq.eventually hK, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with z h hz hz1
    have z0 : 0 < z := hz
    obtain ⟨c0, c1⟩ := hC z z0.le hz1.le
    rw [abs_of_nonneg c0] at h
    have zz : z ^ 2 ≤ z := by rw [sq]; exact mul_le_of_le_one_left z0.le hz1.le
    have : |swing a l (carter M a l (r₀ + z)) - swing a l (carter M a l r₀)| ≤ K * (C * z) := h.trans (by gcongr; exact c1.trans (by gcongr))
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos z0]
    calc |log z| * |swing a l (carter M a l (r₀ + z)) - swing a l (carter M a l r₀)| ≤ |log z| * (K * (C * z)) := by gcongr
      _ = K * C * (z * |log z|) := by ring
  have main := (((hA.add hB).sub ce).div cs s0.ne').add ((small.const_mul (2 / t)).div (cs.mul_const (swing a l (carter M a l r₀))) (mul_pos s0 s0).ne')
  refine ⟨_, main.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have z0 : 0 < z := hz
  have sz := swing_pos (a := a) (l := l) (P.carter_pos z0.le)
  simp only [Function.comp_apply, Pi.div_apply]
  unfold swings
  generalize swing a l (carter M a l (r₀ + z)) = s at *
  generalize swing a l (carter M a l r₀) = s' at *
  field_simp
  ring

theorem Goes.swings_endless {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (c : ℝ) : Tendsto (swings M a l r₀ X Y c) (𝓝[>] 0) atTop := by
  obtain ⟨A, hA⟩ := P.swings_grow hX hY c
  have t0 := sqrt_pos.mpr P.tight_pos
  have s0 := swing_pos (a := a) (l := l) P.leaves
  have r0 : 0 < 2 / (√(tight M a l r₀) * swing a l (carter M a l r₀)) := by positivity
  generalize 2 / (√(tight M a l r₀) * swing a l (carter M a l r₀)) = r at *
  have : Tendsto (fun z : ℝ => -(r * log z)) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.const_mul_atBot r0)
  refine (hA.add_atTop this).congr fun z => ?_
  ring

/-- The rings of a hole that turns, out of the plane of its gas, with nothing taken for granted. From any place outside of `r₀`, seen from any angle, to any
other in the plane of the gas, there is after some first swings a way of light for every swing more, all of them different; they close in on the edge of the
dark; and each passes it `e ^ (-swing √tight)` times as far off as the one before, in the limit. -/
theorem Goes.rings_leaving {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (c : ℝ) :
    ∃ n : ℕ, ∃ z : ℕ → ℝ, (∀ k, 0 < z k ∧ z k < X ∧ z k < Y) ∧
      (∀ k : ℕ, leg M a l r₀ X (z k) + leg M a l r₀ Y (z k) =
        upto_eye a l (carter M a l (r₀ + z k)) c + (n + k) * swing a l (carter M a l (r₀ + z k))) ∧ Function.Injective z ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun k => (carter M a l (r₀ + z (k + 1)) - carter M a l r₀) / (carter M a l (r₀ + z k) - carter M a l r₀)) atTop
        (𝓝 (exp (-(swing a l (carter M a l r₀) * √(tight M a l r₀))))) := by
  obtain ⟨δ, δ0, δX, δY, hc⟩ := P.swings_continuous hX hY c
  obtain ⟨n, hn⟩ := exists_nat_ge (swings M a l r₀ X Y c δ)
  have ex : ∀ k : ℕ, ∃ z ∈ Ioc 0 δ, swings M a l r₀ X Y c z = n + k := fun k => by
    refine gets_there δ0 hc (P.swings_endless hX hY c) ?_
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  choose z hz e using ex
  have inf : Tendsto (fun k : ℕ => (n : ℝ) + k) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have zl : Tendsto z atTop (𝓝 0) := closes_in hc hz (inf.congr fun k => (e k).symm)
  have zw : Tendsto z atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨zl, Eventually.of_forall fun k => (hz k).1⟩
  refine ⟨n, z, fun k => ⟨(hz k).1, (hz k).2.trans_lt δX, (hz k).2.trans_lt δY⟩, fun k => ?_, fun j k h => ?_, zl, ?_⟩
  · have := e k
    unfold swings at this
    rw [div_eq_iff (swing_pos (P.carter_pos (hz k).1.le)).ne'] at this
    linarith
  · have a := e j
    rw [h, e k] at a
    exact_mod_cast (add_left_cancel a).symm
  · obtain ⟨A, hA⟩ := P.swings_grow hX hY c
    have t0 := sqrt_pos.mpr P.tight_pos
    have k0 := P.tight_pos
    have r0 := P.r_pos
    have s0 := swing_pos (a := a) (l := l) P.leaves
    have d0 := P.outside
    have L := hA.comp zw
    have D : Tendsto (fun k => log (z (k + 1)) - log (z k)) atTop (𝓝 (-(swing a l (carter M a l r₀) * √(tight M a l r₀)) / 2)) := by
      have := (((L.comp (tendsto_add_atTop_nat 1)).sub L).sub_const 1).mul_const (√(tight M a l r₀) * swing a l (carter M a l r₀) / 2)
      rw [sub_self, zero_sub] at this
      refine (this.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
      have e0 := e k
      have e1 := e (k + 1)
      push_cast at e1
      simp only [Function.comp_apply]
      rw [e0, e1]
      have g0 : √(tight M a l r₀) * swing a l (carter M a l r₀) ≠ 0 := by positivity
      generalize √(tight M a l r₀) * swing a l (carter M a l r₀) = g at *
      field_simp
      ring
    have R : Tendsto (fun k => (z (k + 1) / z k) ^ 2) atTop (𝓝 (exp (-(swing a l (carter M a l r₀) * √(tight M a l r₀))))) := by
      have := ((continuous_exp.tendsto _).comp D).pow 2
      rw [← exp_natCast_mul] at this
      refine (this.congr fun k => ?_).trans (le_of_eq ?_)
      · simp only [Function.comp_apply]
        rw [exp_sub, exp_log (hz _).1, exp_log (hz _).1]
      · congr 2; push_cast; ring
    have J : Tendsto (fun k => (tight M a l r₀ + 4 * r₀ * z k + z k ^ 2) / ((r₀ + z k) ^ 2 - 2 * M * (r₀ + z k) + a ^ 2)) atTop
        (𝓝 (tight M a l r₀ / (r₀ ^ 2 - 2 * M * r₀ + a ^ 2))) := by
      have c : ContinuousAt (fun z : ℝ => (tight M a l r₀ + 4 * r₀ * z + z ^ 2) / ((r₀ + z) ^ 2 - 2 * M * (r₀ + z) + a ^ 2)) 0 := by
        have : (r₀ + 0) ^ 2 - 2 * M * (r₀ + 0) + a ^ 2 ≠ 0 := by rw [add_zero]; exact d0.ne'
        fun_prop (disch := assumption)
      have := c.tendsto.comp zl
      simpa [Function.comp_def] using this
    have j0 : tight M a l r₀ / (r₀ ^ 2 - 2 * M * r₀ + a ^ 2) ≠ 0 := by positivity
    have F := (J.comp (tendsto_add_atTop_nat 1)).div J j0
    rw [div_self j0] at F
    have := R.mul F
    rw [mul_one] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, Pi.div_apply]
    rw [P.more (hz k).1.le, P.more (hz (k + 1)).1.le, div_pow, div_mul_div_comm]

end

/-- Up in the picture an eye sees light at the root of its Carter's number and something that is the same for all light with the same `l`. There, too, each
ring is as many times nearer to the edge. -/
theorem in_picture {q : ℕ → ℝ} {q₀ b x : ℝ} (h0 : 0 < q₀ + b) (hq : Tendsto q atTop (𝓝 q₀)) (h1 : ∀ k, 0 ≤ q k + b)
    (h : Tendsto (fun k => (q (k + 1) - q₀) / (q k - q₀)) atTop (𝓝 x)) :
    Tendsto (fun k => (√(q (k + 1) + b) - √(q₀ + b)) / (√(q k + b) - √(q₀ + b))) atTop (𝓝 x) := by
  have r0 := sqrt_pos.mpr h0
  have s : Tendsto (fun k => √(q k + b) + √(q₀ + b)) atTop (𝓝 (√(q₀ + b) + √(q₀ + b))) := ((hq.add_const b).sqrt).add_const _
  have n : √(q₀ + b) + √(q₀ + b) ≠ 0 := by positivity
  have F := s.div (s.comp (tendsto_add_atTop_nat 1)) n
  rw [div_self n] at F
  have := h.mul F
  rw [mul_one] at this
  refine this.congr fun k => ?_
  have e : ∀ k, q k - q₀ = (√(q k + b) - √(q₀ + b)) * (√(q k + b) + √(q₀ + b)) := fun k => by
    linear_combination sq_sqrt h0.le - sq_sqrt (h1 k)
  have p : ∀ k, √(q k + b) + √(q₀ + b) ≠ 0 := fun k => by have := sqrt_nonneg (q k + b); positivity
  have p1 := p k
  have p2 := p (k + 1)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e k, e (k + 1)]
  generalize √(q k + b) + √(q₀ + b) = u at *
  generalize √(q (k + 1) + b) + √(q₀ + b) = v at *
  rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ p2, mul_div_mul_right _ _ p1]

/-- Round a hole that does not turn, light goes round at 3/2 of its horizon's radius, `3 M`, and each ring is `e ^ -π` times as far from the edge as the one
before, whichever way round it goes. -/
theorem rings_still {M l : ℝ} (hM : 0 < M) (hl : l ^ 2 < 27 * M ^ 2) :
    Goes M 0 l (3 * M) ∧ swing 0 l (carter M 0 l (3 * M)) * √(tight M 0 l (3 * M)) = π := by
  have k : carter M 0 l (3 * M) = 27 * M ^ 2 - l ^ 2 := by
    unfold carter
    rw [show (3 * M) ^ 2 - 2 * M * (3 * M) + 0 ^ 2 = 3 * M ^ 2 by ring]
    field_simp
    ring
  have q0 : 0 < 27 * M ^ 2 - l ^ 2 := by linarith
  have m2 : 0 < M ^ 2 := by positivity
  have P : Goes M 0 l (3 * M) :=
    ⟨hM, by rw [zero_pow two_ne_zero]; positivity, by linarith, by linarith [show (3 * M) ^ 2 - 2 * M * (3 * M) + 0 ^ 2 = 3 * M ^ 2 by ring], by ring,
      by rw [k]; exact q0⟩
  refine ⟨P, ?_⟩
  have t : tight M 0 l (3 * M) = 27 * M ^ 2 := by unfold tight; rw [k]; ring
  have b : stiff 0 l (27 * M ^ 2 - l ^ 2) = 27 * M ^ 2 := by
    unfold stiff
    rw [show (27 * M ^ 2 - l ^ 2 + l ^ 2 - 0 ^ 2) ^ 2 + 4 * 0 ^ 2 * (27 * M ^ 2 - l ^ 2) = (27 * M ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
    ring
  have s : soft 0 l (27 * M ^ 2 - l ^ 2) = 0 := by unfold soft; simp
  have r : 0 < √(27 * M ^ 2) := sqrt_pos.mpr (by positivity)
  rw [t, k]
  unfold swing upto
  rw [b, s]
  simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- However fast a hole turns, at both ends of the edge of its dark, where the light that goes round is level with the gas, it is `e ^ -π` for each swing, too:
there `l² = 3 r₀² + a²`, and light swings about the plane just as fast as it falls off the balance. -/
theorem both_ends {M a l r₀ : ℝ} (hM : 0 < M) (out : M < r₀) (outside : 0 < r₀ ^ 2 - 2 * M * r₀ + a ^ 2)
    (stays : (r₀ ^ 2 + a ^ 2 - a * l) * (r₀ - M) = 2 * r₀ * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2)) (level : carter M a l r₀ = 0) :
    l ^ 2 = 3 * r₀ ^ 2 + a ^ 2 ∧ swing a l (carter M a l r₀) * √(tight M a l r₀) = π := by
  have r0 : 0 < r₀ := hM.trans out
  have h1 : (l - a) ^ 2 * (r₀ ^ 2 - 2 * M * r₀ + a ^ 2) = (r₀ ^ 2 + a ^ 2 - a * l) ^ 2 := by
    unfold carter at level
    exact ((div_eq_iff outside.ne').mp (sub_eq_zero.mp level)).symm
  have h2 : 4 * r₀ * (r₀ ^ 2 + a ^ 2 - a * l) = 2 * (r₀ - M) * (l - a) ^ 2 := by
    refine mul_right_cancel₀ outside.ne' ?_
    linear_combination -2 * (r₀ ^ 2 + a ^ 2 - a * l) * stays - 2 * (r₀ - M) * h1
  have e : l ^ 2 = 3 * r₀ ^ 2 + a ^ 2 := by
    refine mul_left_cancel₀ (by positivity : r₀ ^ 2 ≠ 0) ?_
    linear_combination -h1 - r₀ * h2
  have t : tight M a l r₀ = 3 * r₀ ^ 2 := by unfold tight; rw [level]; linear_combination -e
  have b : stiff a l 0 = 3 * r₀ ^ 2 := by
    unfold stiff
    rw [show (0 + l ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * 0 = (3 * r₀ ^ 2) ^ 2 by rw [e]; ring, sqrt_sq (by positivity), e]
    ring
  have s : soft a l 0 = 0 := by unfold soft; simp
  have r : 0 < √(3 * r₀ ^ 2) := sqrt_pos.mpr (by positivity)
  refine ⟨e, ?_⟩
  rw [t, level]
  unfold swing upto
  rw [b, s]
  simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- In between the rings can thin out less. Round a hole that turns as fast as one can, light can go round at every distance from its horizon, `M`, to `4 M`,
and each ring is thinner by at most `e ^ (π √(2 (r₀ - M) / (r₀ + 2 M)))`: that is all of `e ^ π` at the far end, and nothing toward the horizon. -/
theorem fastest {M r₀ : ℝ} (hM : 0 < M) (h1 : M < r₀) (h2 : r₀ < 4 * M) :
    Goes M M ((M ^ 2 + 2 * M * r₀ - r₀ ^ 2) / M) r₀ ∧
      swing M ((M ^ 2 + 2 * M * r₀ - r₀ ^ 2) / M) (carter M M ((M ^ 2 + 2 * M * r₀ - r₀ ^ 2) / M) r₀) *
        √(tight M M ((M ^ 2 + 2 * M * r₀ - r₀ ^ 2) / M) r₀) ≤ π * √(2 * (r₀ - M) / (r₀ + 2 * M)) := by
  have r0 : 0 < r₀ := hM.trans h1
  have v0 : 0 < r₀ - M := sub_pos.mpr h1
  obtain ⟨l, hl⟩ : ∃ l, l = (M ^ 2 + 2 * M * r₀ - r₀ ^ 2) / M := ⟨_, rfl⟩
  have ml : M * l = M ^ 2 + 2 * M * r₀ - r₀ ^ 2 := by rw [hl]; field_simp
  have d : r₀ ^ 2 - 2 * M * r₀ + M ^ 2 = (r₀ - M) ^ 2 := by ring
  have w : r₀ ^ 2 + M ^ 2 - M * l = 2 * r₀ * (r₀ - M) := by rw [ml]; ring
  have k : carter M M l r₀ = 4 * r₀ ^ 2 - (l - M) ^ 2 := by
    unfold carter
    rw [d, w]
    field_simp
    ring
  have q : 0 < carter M M l r₀ := by
    have : M ^ 2 * carter M M l r₀ = r₀ ^ 3 * (4 * M - r₀) := by
      rw [k]
      linear_combination -(M * l - M ^ 2 + 2 * M * r₀ - r₀ ^ 2) * ml
    have p : 0 < M ^ 2 * carter M M l r₀ := by rw [this]; have : 0 < 4 * M - r₀ := by linarith
                                               positivity
    exact pos_of_mul_pos_right p (by positivity)
  rw [← hl]
  have P : Goes M M l r₀ := ⟨hM, le_rfl, h1, by rw [d]; positivity, by rw [d, w]; ring, q⟩
  refine ⟨P, ?_⟩
  have t : tight M M l r₀ = 4 * r₀ * (r₀ - M) := by unfold tight; rw [w, k]; ring
  have b : 2 * r₀ * (r₀ + 2 * M) ≤ stiff M l (carter M M l r₀) := by
    have e : carter M M l r₀ + l ^ 2 - M ^ 2 = 2 * r₀ * (r₀ + 2 * M) := by rw [k]; linear_combination 2 * ml
    have : 2 * r₀ * (r₀ + 2 * M) ≤ √((2 * r₀ * (r₀ + 2 * M)) ^ 2 + 4 * M ^ 2 * carter M M l r₀) := by
      refine le_sqrt_of_sq_le ?_
      have : 0 ≤ 4 * M ^ 2 * carter M M l r₀ := by positivity
      linarith
    unfold stiff
    rw [e]
    linarith
  have s0 := soft_nonneg (a := M) (l := l) q
  have b0 : 0 < 2 * r₀ * (r₀ + 2 * M) := by positivity
  have sw : swing M l (carter M M l r₀) ≤ π * (1 / √(2 * r₀ * (r₀ + 2 * M))) := by
    unfold swing upto
    have := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le ((along (a := M) (l := l) q).intervalIntegrable 0 π)
      (intervalIntegrable_const (c := 1 / √(2 * r₀ * (r₀ + 2 * M)))) fun φ _ => ?_
    · simpa using this
    · refine one_div_le_one_div_of_le (sqrt_pos.mpr b0) (sqrt_le_sqrt ?_)
      have : 0 ≤ soft M l (carter M M l r₀) * sin φ ^ 2 := by positivity
      linarith
  have g : √(tight M M l r₀) = √(2 * r₀ * (r₀ + 2 * M)) * √(2 * (r₀ - M) / (r₀ + 2 * M)) := by
    rw [t, ← sqrt_mul b0.le]
    congr 1
    field_simp
    ring
  have r : 0 < √(2 * r₀ * (r₀ + 2 * M)) := sqrt_pos.mpr b0
  rw [g]
  calc swing M l (carter M M l r₀) * (√(2 * r₀ * (r₀ + 2 * M)) * √(2 * (r₀ - M) / (r₀ + 2 * M))) ≤
      π * (1 / √(2 * r₀ * (r₀ + 2 * M))) * (√(2 * r₀ * (r₀ + 2 * M)) * √(2 * (r₀ - M) / (r₀ + 2 * M))) := by gcongr
    _ = π * √(2 * (r₀ - M) / (r₀ + 2 * M)) := by field_simp

/-- So round such a hole there is light whose rings thin out as little as one likes. -/
theorem hardly_thinner {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ l r₀, Goes M M l r₀ ∧ swing M l (carter M M l r₀) * √(tight M M l r₀) < ε := by
  have c : ContinuousAt (fun r : ℝ => π * √(2 * (r - M) / (r + 2 * M))) M := by
    have : M + 2 * M ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h := c.eventually (gt_mem_nhds (show π * √(2 * (M - M) / (M + 2 * M)) < ε by simpa using hε))
  have far : ∀ᶠ r in 𝓝[>] M, r < 4 * M := nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((h.filter_mono nhdsWithin_le_nhds).and far).and self_mem_nhdsWithin).exists
  obtain ⟨P, le⟩ := fastest hM h3 h2
  exact ⟨_, r, P, le.trans_lt h1⟩

end BlackHole.Leaving
