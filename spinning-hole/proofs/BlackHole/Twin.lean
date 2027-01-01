import BlackHole.Rate

/-!
Counting with pairs of numbers: one for light that turns back outside of the edge of the dark, one for its likeness on the other side. Both numbers of a pair are near the same number, and how far
apart they are is known more closely still, in step with how little the hole lacks of the fastest. Sums, products, parts and roots of such pairs are such pairs again, each with its own two
bounds. `Finer.lean` needs it for the second term of the light-ring law.
-/

namespace BlackHole.Between

open Real

/-- `f` and `g` are within `A z` of `f₀`, and `f - g` is within `B r z` of `2 f₁ r`. -/
structure Twin (A B z r f₀ f₁ f g : ℝ) : Prop where
  z0 : 0 ≤ z
  z1 : z ≤ 1 / 200
  r0 : 0 ≤ r
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  one : |f - f₀| ≤ A * z
  two : |g - f₀| ≤ A * z
  odd : |f - g - 2 * f₁ * r| ≤ B * (r * z)

section
variable {A B A' B' z r f₀ f₁ f g f₀' f₁' f' g' F₀ F₁ M₀ M₁ M₀' M₁' L Cₐ C_b : ℝ}

theorem Twin.small (h : Twin A B z r f₀ f₁ f g) : A * z ≤ A / 200 := by
  have := mul_le_mul_of_nonneg_left h.z1 h.A0
  linarith

theorem Twin.wider (h : Twin A B z r f₀ f₁ f g) (hA : A ≤ Cₐ) (hB : B ≤ C_b) (e₀ : f₀ = F₀) (e₁ : f₁ = F₁) : Twin Cₐ C_b z r F₀ F₁ f g := by
  subst e₀ e₁
  have rz := mul_nonneg h.r0 h.z0
  exact ⟨h.z0, h.z1, h.r0, h.A0.trans hA, h.B0.trans hB, h.one.trans (mul_le_mul_of_nonneg_right hA h.z0), h.two.trans (mul_le_mul_of_nonneg_right hA h.z0),
    h.odd.trans (mul_le_mul_of_nonneg_right hB rz)⟩

/-- The same number twice. -/
theorem Twin.same (z0 : 0 ≤ z) (z1 : z ≤ 1 / 200) (r0 : 0 ≤ r) (A0 : 0 ≤ A) (h : |f - f₀| ≤ A * z) : Twin A 0 z r f₀ 0 f f :=
  ⟨z0, z1, r0, A0, le_rfl, h, h, by simp⟩

theorem Twin.add (h : Twin A B z r f₀ f₁ f g) (h' : Twin A' B' z r f₀' f₁' f' g') (hA : A + A' ≤ Cₐ) (hB : B + B' ≤ C_b) (e₀ : f₀ + f₀' = F₀) (e₁ : f₁ + f₁' = F₁) :
    Twin Cₐ C_b z r F₀ F₁ (f + f') (g + g') := by
  subst e₀ e₁
  refine Twin.wider (A := A + A') (B := B + B') ⟨h.z0, h.z1, h.r0, add_nonneg h.A0 h'.A0, add_nonneg h.B0 h'.B0, ?_, ?_, ?_⟩ hA hB rfl rfl
  · rw [show f + f' - (f₀ + f₀') = (f - f₀) + (f' - f₀') by ring]
    linarith [abs_add_le (f - f₀) (f' - f₀'), h.one, h'.one]
  · rw [show g + g' - (f₀ + f₀') = (g - f₀) + (g' - f₀') by ring]
    linarith [abs_add_le (g - f₀) (g' - f₀'), h.two, h'.two]
  · rw [show f + f' - (g + g') - 2 * (f₁ + f₁') * r = (f - g - 2 * f₁ * r) + (f' - g' - 2 * f₁' * r) by ring]
    linarith [abs_add_le (f - g - 2 * f₁ * r) (f' - g' - 2 * f₁' * r), h.odd, h'.odd]

theorem Twin.neg (h : Twin A B z r f₀ f₁ f g) : Twin A B z r (-f₀) (-f₁) (-f) (-g) := by
  refine ⟨h.z0, h.z1, h.r0, h.A0, h.B0, ?_, ?_, ?_⟩
  · rw [show -f - -f₀ = -(f - f₀) by ring, abs_neg]; exact h.one
  · rw [show -g - -f₀ = -(g - f₀) by ring, abs_neg]; exact h.two
  · rw [show -f - -g - 2 * -f₁ * r = -(f - g - 2 * f₁ * r) by ring, abs_neg]; exact h.odd

/-- And with a number that is always the same. -/
theorem Twin.plus (h : Twin A B z r f₀ f₁ f g) (c : ℝ) (e₀ : c + f₀ = F₀) : Twin A B z r F₀ f₁ (c + f) (c + g) := by
  subst e₀
  refine ⟨h.z0, h.z1, h.r0, h.A0, h.B0, ?_, ?_, ?_⟩
  · rw [add_sub_add_left_eq_sub]; exact h.one
  · rw [add_sub_add_left_eq_sub]; exact h.two
  · rw [add_sub_add_left_eq_sub]; exact h.odd

theorem Twin.times (h : Twin A B z r f₀ f₁ f g) {c : ℝ} (c0 : 0 ≤ c) (hA : c * A ≤ Cₐ) (hB : c * B ≤ C_b) (e₀ : c * f₀ = F₀) (e₁ : c * f₁ = F₁) :
    Twin Cₐ C_b z r F₀ F₁ (c * f) (c * g) := by
  subst e₀ e₁
  refine Twin.wider (A := c * A) (B := c * B) ⟨h.z0, h.z1, h.r0, mul_nonneg c0 h.A0, mul_nonneg c0 h.B0, ?_, ?_, ?_⟩ hA hB rfl rfl
  · rw [← mul_sub, abs_mul, abs_of_nonneg c0, mul_assoc]; exact mul_le_mul_of_nonneg_left h.one c0
  · rw [← mul_sub, abs_mul, abs_of_nonneg c0, mul_assoc]; exact mul_le_mul_of_nonneg_left h.two c0
  · rw [show c * f - c * g - 2 * (c * f₁) * r = c * (f - g - 2 * f₁ * r) by ring, abs_mul, abs_of_nonneg c0]
    linarith [mul_le_mul_of_nonneg_left h.odd c0]

theorem Twin.size (h : Twin A B z r f₀ f₁ f g) (m : |f₀| ≤ M₀) : |f| ≤ M₀ + A / 200 ∧ |g| ≤ M₀ + A / 200 := by
  have s := h.small
  constructor
  · have := abs_add_le (f - f₀) f₀
    rw [sub_add_cancel] at this
    linarith [h.one]
  · have := abs_add_le (g - f₀) f₀
    rw [sub_add_cancel] at this
    linarith [h.two]

theorem Twin.mul (h : Twin A B z r f₀ f₁ f g) (h' : Twin A' B' z r f₀' f₁' f' g') (m₀ : |f₀| ≤ M₀) (m₁ : |f₁| ≤ M₁) (m₀' : |f₀'| ≤ M₀') (m₁' : |f₁'| ≤ M₁')
    (hA : A * (M₀' + A' / 200) + M₀ * A' ≤ Cₐ) (hB : B * (M₀' + A' / 200) + 2 * M₁ * A' + (B' * (M₀ + A / 200) + 2 * M₁' * A) ≤ C_b)
    (e₀ : f₀ * f₀' = F₀) (e₁ : f₁ * f₀' + f₀ * f₁' = F₁) : Twin Cₐ C_b z r F₀ F₁ (f * f') (g * g') := by
  subst e₀ e₁
  have z0 := h.z0
  have r0 := h.r0
  have A0 := h.A0
  have A0' := h'.A0
  have B0 := h.B0
  have B0' := h'.B0
  have n₀ := (abs_nonneg _).trans m₀
  have n₁ := (abs_nonneg _).trans m₁
  have n₀' := (abs_nonneg _).trans m₀'
  have n₁' := (abs_nonneg _).trans m₁'
  have s := h.size m₀
  have s' := h'.size m₀'
  refine Twin.wider (A := A * (M₀' + A' / 200) + M₀ * A') (B := B * (M₀' + A' / 200) + 2 * M₁ * A' + (B' * (M₀ + A / 200) + 2 * M₁' * A))
    ⟨z0, h.z1, r0, by positivity, by positivity, ?_, ?_, ?_⟩ hA hB rfl rfl
  · rw [show f * f' - f₀ * f₀' = (f - f₀) * f' + f₀ * (f' - f₀') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul h.one s'.1 (abs_nonneg _) (by positivity)
    have b := mul_le_mul m₀ h'.one (abs_nonneg _) n₀
    linarith
  · rw [show g * g' - f₀ * f₀' = (g - f₀) * g' + f₀ * (g' - f₀') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul h.two s'.2 (abs_nonneg _) (by positivity)
    have b := mul_le_mul m₀ h'.two (abs_nonneg _) n₀
    linarith
  · rw [show f * f' - g * g' - 2 * (f₁ * f₀' + f₀ * f₁') * r = ((f - g - 2 * f₁ * r) * f' + 2 * r * (f₁ * (f' - f₀'))) +
      ((f' - g' - 2 * f₁' * r) * g + 2 * r * (f₁' * (g - f₀))) by ring]
    have a := mul_le_mul h.odd s'.1 (abs_nonneg _) (by positivity)
    have b := mul_le_mul m₁ h'.one (abs_nonneg _) n₁
    have a' := mul_le_mul h'.odd s.2 (abs_nonneg _) (by positivity)
    have b' := mul_le_mul m₁' h.two (abs_nonneg _) n₁'
    have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * r)
    have c' := mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ 2 * r)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    have e : ∀ x y : ℝ, |2 * r * (x * y)| = 2 * r * (|x| * |y|) := fun x y => by rw [abs_mul, abs_mul x, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
    rw [e, e, abs_mul _ f', abs_mul _ g]
    linarith

theorem Twin.above (h : Twin A B z r f₀ f₁ f g) (hL : L + A / 200 ≤ f₀) : L ≤ f ∧ L ≤ g := by
  have s := h.small
  exact ⟨by linarith [(abs_le.mp h.one).1], by linarith [(abs_le.mp h.two).1]⟩

theorem Twin.inv (h : Twin A B z r f₀ f₁ f g) (L0 : 0 < L) (hL : L + A / 200 ≤ f₀) (m₁ : |f₁| ≤ M₁) (hA : A / L ^ 2 ≤ Cₐ) (hB : B / L ^ 2 + 4 * M₁ * A / L ^ 3 ≤ C_b)
    (e₀ : f₀ * F₀ = 1) (e₁ : f₁ * F₀ ^ 2 = -F₁) : Twin Cₐ C_b z r F₀ F₁ (1 / f) (1 / g) := by
  have z0 := h.z0
  have r0 := h.r0
  have A0 := h.A0
  have B0 := h.B0
  have n₁ := (abs_nonneg _).trans m₁
  obtain ⟨lf, lg⟩ := h.above hL
  have l₀ : L ≤ f₀ := by linarith [h.A0]
  have p₀ := L0.trans_le l₀
  have pf := L0.trans_le lf
  have pg := L0.trans_le lg
  obtain rfl : F₀ = 1 / f₀ := by rw [eq_div_iff p₀.ne']; linarith
  obtain rfl : F₁ = -(f₁ / f₀ ^ 2) := by rw [← neg_eq_iff_eq_neg, ← e₁]; field_simp
  have part : ∀ x, L ≤ x → |x - f₀| ≤ A * z → |1 / x - 1 / f₀| ≤ A / L ^ 2 * z := fun x lx hx => by
    have px := L0.trans_le lx
    rw [show 1 / x - 1 / f₀ = -((x - f₀) / (x * f₀)) by field_simp; ring, abs_neg, abs_div, abs_of_pos (mul_pos px p₀), div_mul_eq_mul_div, pow_two]
    gcongr
  refine Twin.wider (A := A / L ^ 2) (B := B / L ^ 2 + 4 * M₁ * A / L ^ 3) ⟨z0, h.z1, r0, by positivity, by positivity, part f lf h.one, part g lg h.two, ?_⟩ hA hB rfl rfl
  rw [show 1 / f - 1 / g - 2 * -(f₁ / f₀ ^ 2) * r = -((f - g - 2 * f₁ * r) / (f * g)) + 2 * r * (f₁ * ((g - f₀) / (f₀ * (f * g)) + (f - f₀) / (f₀ * (f₀ * f)))) by
    field_simp; ring]
  have a : |(f - g - 2 * f₁ * r) / (f * g)| ≤ B * (r * z) / (L * L) := by
    rw [abs_div, abs_of_pos (mul_pos pf pg)]
    have := h.odd
    gcongr
  have b : |(g - f₀) / (f₀ * (f * g))| ≤ A * z / (L * (L * L)) := by
    rw [abs_div, abs_of_pos (mul_pos p₀ (mul_pos pf pg))]
    have := h.two
    gcongr
  have c : |(f - f₀) / (f₀ * (f₀ * f))| ≤ A * z / (L * (L * L)) := by
    rw [abs_div, abs_of_pos (mul_pos p₀ (mul_pos p₀ pf))]
    have := h.one
    gcongr
  have d := mul_le_mul m₁ ((abs_add_le _ _).trans (add_le_add b c)) (abs_nonneg _) n₁
  have e := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2 * r)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul (2 * r), abs_mul f₁, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
  refine (add_le_add a e).trans (le_of_eq ?_)
  field_simp
  ring

theorem Twin.root (h : Twin A B z r f₀ f₁ f g) (L0 : 0 < L) (hL : L ^ 2 + A / 200 ≤ f₀) (m₁ : |f₁| ≤ M₁) (hA : A / (2 * L) ≤ Cₐ)
    (hB : B / (2 * L) + M₁ * A / (2 * L ^ 3) ≤ C_b) (p : 0 < F₀) (e₀ : F₀ ^ 2 = f₀) (e₁ : 2 * F₀ * F₁ = f₁) : Twin Cₐ C_b z r F₀ F₁ √f √g := by
  have z0 := h.z0
  have r0 := h.r0
  have A0 := h.A0
  have B0 := h.B0
  have n₁ := (abs_nonneg _).trans m₁
  obtain ⟨lf, lg⟩ := h.above hL
  have l₀ : L ≤ F₀ := by
    refine (sq_le_sq₀ L0.le p.le).mp ?_
    linarith [h.A0]
  have L2 : 0 < L ^ 2 := by positivity
  have sf : L ≤ √f := le_sqrt_of_sq_le lf
  have sg : L ≤ √g := le_sqrt_of_sq_le lg
  have f2 : √f ^ 2 = f := sq_sqrt (L2.le.trans lf)
  have g2 : √g ^ 2 = g := sq_sqrt (L2.le.trans lg)
  have part : ∀ x, L ≤ √x → √x ^ 2 = x → |x - f₀| ≤ A * z → |√x - F₀| ≤ A / (2 * L) * z := fun x lx x2 hx => by
    have px := L0.trans_le lx
    rw [show √x - F₀ = (x - f₀) / (√x + F₀) by rw [eq_div_iff (by positivity), ← e₀]; linear_combination x2, abs_div, abs_of_pos (by positivity : 0 < √x + F₀), div_mul_eq_mul_div]
    gcongr
    linarith
  have pf := L0.trans_le sf
  have pg := L0.trans_le sg
  have a1 := part f sf f2 h.one
  have a2 := part g sg g2 h.two
  refine Twin.wider (A := A / (2 * L)) (B := B / (2 * L) + M₁ * A / (2 * L ^ 3)) ⟨z0, h.z1, r0, by positivity, by positivity, a1, a2, ?_⟩ hA hB rfl rfl
  have key : √f - √g - 2 * F₁ * r = (f - g - 2 * f₁ * r) / (√f + √g) - r * (f₁ * (((√f - F₀) + (√g - F₀)) / (F₀ * (√f + √g)))) := by
    rw [← e₁]
    field_simp
    linear_combination f2 - g2
  rw [key]
  have a : |(f - g - 2 * f₁ * r) / (√f + √g)| ≤ B * (r * z) / (2 * L) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < √f + √g)]
    have := h.odd
    gcongr
    linarith
  have b : |((√f - F₀) + (√g - F₀)) / (F₀ * (√f + √g))| ≤ (A / (2 * L) * z + A / (2 * L) * z) / (L * (2 * L)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < F₀ * (√f + √g))]
    have := (abs_add_le (√f - F₀) (√g - F₀)).trans (add_le_add a1 a2)
    gcongr
    linarith
  have d := mul_le_mul m₁ b (abs_nonneg _) n₁
  have e := mul_le_mul_of_nonneg_left d r0
  refine (abs_sub _ _).trans ?_
  rw [abs_mul r, abs_mul f₁, abs_of_nonneg r0]
  refine (add_le_add a e).trans (le_of_eq ?_)
  field_simp
  ring

end

end BlackHole.Between
