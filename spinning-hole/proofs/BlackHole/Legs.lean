import BlackHole.Ends

/-!
One half of the way of light, from where it turns back to any place outside, with the second term and a bound on what is left.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- The same thing twice, as a pair. -/
theorem Twin.near {z A f₀ f : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 200) (A0 : 0 ≤ A) (h : |f - f₀| ≤ A * z) : Twin A 0 z 0 f₀ 0 f f :=
  Twin.same z0 z1 le_rfl A0 h

theorem Twin.near_mul {A A' z f₀ f g f₀' f' g' M₀ M₀' Cₐ F₀ : ℝ} (h : Twin A 0 z 0 f₀ 0 f g) (h' : Twin A' 0 z 0 f₀' 0 f' g') (m₀ : |f₀| ≤ M₀) (m₀' : |f₀'| ≤ M₀')
    (hA : A * (M₀' + A' / 200) + M₀ * A' ≤ Cₐ) (e₀ : f₀ * f₀' = F₀) : Twin Cₐ 0 z 0 F₀ 0 (f * f') (g * g') :=
  h.mul h' m₀ (by simp : |(0 : ℝ)| ≤ 0) m₀' (by simp : |(0 : ℝ)| ≤ 0) hA (by simp) e₀ (by simp)

/-- The constant that goes with a place, `u` being one over how far out it is: `0` for far away. -/
noncomputable def rest (u : ℝ) : ℝ :=
  8 * √3 / 9 + 4 * √3 / 9 * (log (18 * (2 - u)) / 2 - 1 / 2 - log (√3 + √(1 + u)) + √3 / (√3 + √(1 + u))) - 4 * √3 / (3 * (2 - u))

section
variable {a S m n l k r c β s : ℝ} (T : Turns a S m n l k r c β s)
include T

set_option maxHeartbeats 2000000 in
-- Many short steps in one count.
/-- The part that both horizons pull at, from `Y` on. -/
theorem Turns.horizons_tail {P Q Y : ℝ} (hY : 0 < Y) (hP : P = (1 + a / S - 2 / (1 + k)) / (a * √(2 / (1 + k) + l)))
    (hQ : Q = -(1 + a / S - 2 / (1 - k)) / (a * √(2 / (1 - k) + l))) :
    (∀ y, HasDerivAt (fun y => a / k * (reach (2 / (1 + k) - m) (n - m) P y + reach (2 / (1 - k) - m) (n - m) Q y))
      (8 / (1 - k ^ 2) * ((((1 + a / S - m) - (2 / (1 + k) - m)) / √(2 / (1 + k) + l) / (y ^ 2 + (2 / (1 + k) - m)) +
        ((2 / (1 - k) - m) - (1 + a / S - m)) / √(2 / (1 - k) + l) / (y ^ 2 + (2 / (1 - k) - m))) / ((2 / (1 - k) - m) - (2 / (1 + k) - m))) / √(y ^ 2 + (n - m))) y) ∧
    |a / k * ((log (2 / (1 + k) - m + P) - log (2 / (1 + k) - m - P)) + (log (2 / (1 - k) - m + Q) - log (2 / (1 - k) - m - Q))) -
      (a / k * (reach (2 / (1 + k) - m) (n - m) P Y + reach (2 / (1 - k) - m) (n - m) Q Y) + 8 * √3 / 3 / (2 * Y ^ 2))| ≤
        8.1 * (β + k) / (2 * Y ^ 2) + 75.5 * (β + k) / (4 * Y ^ 4) := by
  obtain ⟨H, H'⟩ := T.poles
  rw [← hP] at H
  rw [← hQ] at H'
  obtain ⟨x1, x2, p0, p1, q1, pq, C1⟩ := T.roots
  obtain ⟨g1, g2⟩ := T.small
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have a0 := T.a0
  have l0 := T.l0
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have C0 := T.front
  have ρ0 := H.ρ0
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have h3 : 0 < 1 - k ^ 2 := by nlinarith
  have hx2 : √(2 / (1 + k) + l) ^ 2 = 2 / (1 + k) + l := sq_sqrt (by positivity)
  have hx2' : √(2 / (1 - k) + l) ^ 2 = 2 / (1 - k) + l := sq_sqrt (by positivity)
  have pq' : 2 / (1 - k) - m - (2 / (1 + k) - m) = 4 * k / (1 - k ^ 2) := by linarith
  have hlt : 2 / (1 + k) - m < 2 / (1 - k) - m := by
    have : 0 < 4 * k / (1 - k ^ 2) := by positivity
    linarith
  have aP : a * P = ((1 + a / S - m) - (2 / (1 + k) - m)) / √(2 / (1 + k) + l) := by rw [hP]; field_simp; ring
  have aQ : a * Q = ((2 / (1 - k) - m) - (1 + a / S - m)) / √(2 / (1 - k) + l) := by rw [hQ]; field_simp; ring
  generalize √(2 / (1 + k) + l) = x at *
  generalize √(2 / (1 - k) + l) = x' at *
  generalize 2 / (1 + k) - m = p at *
  generalize hqq : 2 / (1 - k) - m = q at *
  generalize 1 + a / S - m = C at *
  generalize n - m = ρ at *
  have X : 1.72 ≤ x := by linarith [(abs_le.mp x1).1]
  have X' : 1.72 ≤ x' := by linarith [(abs_le.mp x2).1]
  have x0 : 0 < x := by linarith
  have x0' : 0 < x' := by linarith
  have xx : x' ^ 2 - x ^ 2 = q - p := by rw [hx2, hx2', pq', ← pq]; ring
  have der : ∀ y, HasDerivAt (fun y => a / k * (reach p ρ P y + reach q ρ Q y))
      (8 / (1 - k ^ 2) * (((C - p) / x / (y ^ 2 + p) + (q - C) / x' / (y ^ 2 + q)) / (q - p)) / √(y ^ 2 + ρ)) y := fun y => by
    refine (((H.deriv y).add (H'.deriv y)).const_mul (a / k)).congr_deriv ?_
    have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
    have w1 : 0 < y ^ 2 + p := by positivity
    have w2 : 0 < y ^ 2 + q := by nlinarith [sq_nonneg y]
    rw [← aP, ← aQ, pq']
    field_simp
    ring
  refine ⟨der, ?_⟩
  have lim : Tendsto (fun y => a / k * (reach p ρ P y + reach q ρ Q y)) atTop (𝓝 (a / k * ((log (p + P) - log (p - P)) + (log (q + Q) - log (q - Q))))) :=
    (H.tends.add H'.tends).const_mul _
  refine end_near hY (fun y _ => der y) lim fun y hy => ?_
  have w0 : 0 < y ^ 2 := by positivity
  have q0' : 0 < q := by linarith
  have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
  have s2 : √(y ^ 2 + ρ) ^ 2 = y ^ 2 + ρ := sq_sqrt (by positivity)
  rw [first_part x0 x0' xx (by positivity) (by positivity) hlt]
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (x * x' * (x + x')) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 0.0983 := by
    rw [ht, div_le_iff₀ (by positivity)]
    have : (1.72 : ℝ) * 1.72 * (1.72 + 1.72) ≤ x * x' * (x + x') := by gcongr
    linarith
  rw [← ht]
  have ix : |1 / x - √3 / 3| ≤ 0.34 * (β + k) := by
    rw [show 1 / x - √3 / 3 = -((x - √3) * (√3 / (3 * x))) by field_simp; linear_combination -q2, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < √3 / (3 * x))]
    have : √3 / (3 * x) ≤ 0.34 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ 1 * (β + k) * 0.34 := by gcongr
      _ = _ := by ring
  have qC : |(q - C) * t| ≤ 0.61 * (β + k) := by
    rw [abs_mul, abs_of_pos t0]
    have : |q - C| ≤ 6.2 * (β + k) := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 6.2 * (β + k) * 0.0983 := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / x - (q - C) * t := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = C / x - p * (q - C) * t := ⟨_, rfl⟩
  have α1 : |α - √3 / 3| ≤ 0.95 * (β + k) := by
    rw [hα, show 1 / x - (q - C) * t - √3 / 3 = (1 / x - √3 / 3) - (q - C) * t by ring]
    linarith [abs_sub (1 / x - √3 / 3) ((q - C) * t)]
  have ω1 : |ω| ≤ 2.5 * (β + k) := by
    have e1 : |C / x| ≤ 4.1 * (β + k) / 1.72 := by rw [abs_div, abs_of_pos C0, abs_of_pos x0]; gcongr
    have e2 : |p * (q - C) * t| ≤ 0.021 * (0.61 * (β + k)) := by
      rw [mul_assoc, abs_mul, abs_of_pos p0]
      gcongr
      linarith
    rw [hω]
    have := abs_sub (C / x) (p * (q - C) * t)
    have : 4.1 * (β + k) / 1.72 ≤ 2.4 * (β + k) := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  rw [← hα, ← hω]
  obtain ⟨α2, α3⟩ := abs_le.mp α1
  have αp : 0 < α := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (y ^ 2 + p) * (y ^ 2 + q) * √(y ^ 2 + ρ) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have y5 : y ^ 5 ≤ R := by
    have : y ≤ √(y ^ 2 + ρ) := le_sqrt_of_sq_le (by linarith)
    calc y ^ 5 = y ^ 2 * y ^ 2 * y := by ring
      _ ≤ (y ^ 2 + p) * (y ^ 2 + q) * √(y ^ 2 + ρ) := by gcongr <;> linarith
      _ = R := hR.symm
  have Rw : R * (y ^ 2 - (p + q + ρ / 2)) ≤ y ^ 2 * y ^ 5 := by
    rcases le_total (y ^ 2 - (p + q + ρ / 2)) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos R0.le h
      have : 0 ≤ y ^ 2 * y ^ 5 := by positivity
      linarith
    · have e1 : √(y ^ 2 + ρ) ≤ (y ^ 2 + ρ / 2) / y := by
        rw [le_div_iff₀ hy]
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, s2]
        nlinarith [sq_nonneg ρ]
      have sq := squeeze w0 p0 q0' (half_pos ρ0)
      calc _ ≤ (y ^ 2 + p) * (y ^ 2 + q) * ((y ^ 2 + ρ / 2) / y) * (y ^ 2 - (p + q + ρ / 2)) := by rw [hR]; gcongr
        _ = (y ^ 2 + p) * (y ^ 2 + q) * (y ^ 2 + ρ / 2) * (y ^ 2 - (p + q + ρ / 2)) / y := by ring
        _ ≤ (y ^ 2) ^ 4 / y := by gcongr
        _ = _ := by field_simp
  have y3 : 0 < y ^ 3 := by positivity
  have y50 : 0 < y ^ 5 := by positivity
  have big : 8 / (1 - k ^ 2) ≤ 8 + 0.01 * k := by rw [div_le_iff₀ h3]; nlinarith
  have low : 8 ≤ 8 / (1 - k ^ 2) := by rw [le_div_iff₀ h3]; nlinarith
  have big' : 8 / (1 - k ^ 2) ≤ 8.001 := by linarith
  generalize 8 / (1 - k ^ 2) = K at *
  have A1 : |α * y ^ 2 / R - α / y ^ 3| ≤ 6.83 * (β + k) / y ^ 5 := by
    have e : α * y ^ 2 / R - α / y ^ 3 = -(α * (y ^ 2 * (R - y ^ 5) / R) / y ^ 5) := by field_simp; ring
    have f0 : 0 ≤ y ^ 2 * (R - y ^ 5) / R := by have : 0 ≤ R - y ^ 5 := by linarith
                                                positivity
    have f1 : y ^ 2 * (R - y ^ 5) / R ≤ p + q + ρ / 2 := by rw [div_le_iff₀ R0]; linarith
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    have top : α * (y ^ 2 * (R - y ^ 5) / R) ≤ 0.583 * (11.7 * (β + k)) := mul_le_mul (by linarith) (by linarith) f0 (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) y50.le
  have A2 : |ω / R| ≤ 2.5 * (β + k) / y ^ 5 := by
    rw [abs_div, abs_of_pos R0]
    have : 0 ≤ 2.5 * (β + k) := by linarith
    gcongr
  have e : K * ((α * y ^ 2 + ω) / ((y ^ 2 + p) * (y ^ 2 + q))) / √(y ^ 2 + ρ) - 8 * √3 / 3 / y ^ 3 =
      K * (α * y ^ 2 / R - α / y ^ 3) + K * (ω / R) + (K * (α - √3 / 3) + (K - 8) * (√3 / 3)) / y ^ 3 := by rw [hR]; field_simp; ring
  rw [e]
  have B1 : |K * (α * y ^ 2 / R - α / y ^ 3)| ≤ 8.001 * (6.83 * (β + k) / y ^ 5) := by rw [abs_mul, abs_of_pos (by linarith : 0 < K)]; gcongr
  have B2 : |K * (ω / R)| ≤ 8.001 * (2.5 * (β + k) / y ^ 5) := by rw [abs_mul, abs_of_pos (by linarith : 0 < K)]; gcongr
  have B3 : |(K * (α - √3 / 3) + (K - 8) * (√3 / 3)) / y ^ 3| ≤ 8.1 * (β + k) / y ^ 3 := by
    rw [abs_div, abs_of_pos y3]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < K), abs_of_nonneg (by linarith : 0 ≤ K - 8), abs_of_pos (by positivity : 0 < √3 / 3)]
    have c1 : K * |α - √3 / 3| ≤ 8.001 * (0.95 * (β + k)) := by gcongr
    have c2 : (K - 8) * (√3 / 3) ≤ 0.01 * k * 1 := by gcongr <;> linarith
    linarith
  have sum : 8.001 * (6.83 * (β + k) / y ^ 5) + 8.001 * (2.5 * (β + k) / y ^ 5) ≤ 75.5 * (β + k) / y ^ 5 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    gcongr
    linarith
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

set_option maxHeartbeats 2000000 in
-- Many short steps in one count.
/-- The smooth rest is as good as that of the fastest. -/
theorem Turns.smooth_near {y us : ℝ} (hu : 0 ≤ us) (hy : y ^ 2 ≤ m - us) {x x' : ℝ} (hx : |x - √3| ≤ 1 * (β + k)) (hx' : |x' - √3| ≤ 1 * (β + k)) :
    |(x + x' + √(m + l - y ^ 2)) / (x * x' * √(m + l - y ^ 2) * (x + x') * (x + √(m + l - y ^ 2)) * (x' + √(m + l - y ^ 2))) - smooth √(3 - y ^ 2)| ≤ 1.35 * (β + k) ∧
    0 ≤ smooth √(3 - y ^ 2) ∧ smooth √(3 - y ^ 2) ≤ 0.068 := by
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨g1, g2⟩ := T.small
  obtain ⟨l1, l2⟩ := abs_le.mp T.about_l
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have z0 : 0 ≤ β + k := by linarith [T.b0, T.k0]
  have ms := T.ms
  have s0 := T.s0
  have y0 := sq_nonneg y
  have v1 : 0.99 ≤ m + l - y ^ 2 := by linarith
  have v2 : 1 ≤ 3 - y ^ 2 := by linarith
  have e1 : 0.99 ≤ √(m + l - y ^ 2) := le_sqrt_of_sq_le (by norm_num; linarith)
  have e2 : 1 ≤ √(3 - y ^ 2) := le_sqrt_of_sq_le (by linarith)
  have e3 : √(3 - y ^ 2) ≤ √3 := sqrt_le_sqrt (by linarith)
  have f1 : √(m + l - y ^ 2) ^ 2 = m + l - y ^ 2 := sq_sqrt (by linarith)
  have f2 : √(3 - y ^ 2) ^ 2 = 3 - y ^ 2 := sq_sqrt (by linarith)
  have he : |√(m + l - y ^ 2) - √(3 - y ^ 2)| ≤ 2.8 * (β + k) := by
    have : √(m + l - y ^ 2) - √(3 - y ^ 2) = (m + l - 3) / (√(m + l - y ^ 2) + √(3 - y ^ 2)) := by rw [eq_div_iff (by positivity)]; linear_combination f1 - f2
    rw [this, abs_div, abs_of_pos (by positivity : 0 < √(m + l - y ^ 2) + √(3 - y ^ 2)), div_le_iff₀ (by positivity)]
    have h : |m + l - 3| ≤ 5.5 * (β + k) := by rw [abs_le]; constructor <;> linarith
    have : (β + k) * 1.99 ≤ (β + k) * (√(m + l - y ^ 2) + √(3 - y ^ 2)) := by gcongr; linarith
    linarith
  generalize √(m + l - y ^ 2) = e at *
  generalize √(3 - y ^ 2) = e₀ at *
  have b (x y : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ y) : |x| ≤ y := by rwa [abs_of_nonneg h1]
  have big : 77 ≤ √3 * √3 * e₀ * (√3 + √3) * (√3 + e₀) * (√3 + e₀) := by
    calc (77 : ℝ) ≤ 1.732 * 1.732 * 1 * (1.732 + 1.732) * (1.732 + 1) * (1.732 + 1) := by norm_num
      _ ≤ _ := by gcongr
  have Tx := Twin.near z0 z1 zero_le_one hx
  have Tx' := Twin.near z0 z1 zero_le_one hx'
  have Te := Twin.near z0 z1 (by norm_num) he
  have sum := (Tx.add Tx' (Cₐ := 2) (C_b := 0) (F₀ := √3 + √3) (F₁ := 0) (by norm_num) (by norm_num) rfl (by norm_num))
  have top := sum.add Te (Cₐ := 4.8) (C_b := 0) (F₀ := 2 * √3 + e₀) (F₁ := 0) (by norm_num) (by norm_num) (by ring) (by norm_num)
  have h1 := Tx.near_mul Tx' (M₀ := 1.7321) (M₀' := 1.7321) (Cₐ := 3.48) (b _ _ q0.le hi) (b _ _ q0.le hi) (by norm_num) rfl
  have h2 := h1.near_mul Te (M₀ := 3.0002) (M₀' := 1.7321) (Cₐ := 14.6) (b _ _ (by positivity) (by nlinarith)) (b _ _ (by linarith) (by linarith)) (by norm_num) rfl
  have h3 := h2.near_mul sum (M₀ := 5.1967) (M₀' := 3.4642) (Cₐ := 61.2) (b _ _ (by positivity) (by nlinarith)) (b _ _ (by linarith) (by linarith)) (by norm_num) rfl
  have g := Tx.add Te (Cₐ := 3.8) (C_b := 0) (F₀ := √3 + e₀) (F₁ := 0) (by norm_num) (by norm_num) rfl (by norm_num)
  have g' := Tx'.add Te (Cₐ := 3.8) (C_b := 0) (F₀ := √3 + e₀) (F₁ := 0) (by norm_num) (by norm_num) rfl (by norm_num)
  have i1 : √3 * √3 * e₀ * (√3 + √3) ≤ 18.0025 := by
    have : √3 * √3 * e₀ * (√3 + √3) = 6 * (√3 * e₀) := by linear_combination 2 * √3 * e₀ * q2
    rw [this]
    have : √3 * e₀ ≤ √3 * √3 := by gcongr
    nlinarith
  have h4 := h3.near_mul g (M₀ := 18.0025) (M₀' := 3.4642) (Cₐ := 281.7) (b _ _ (by positivity) i1) (b _ _ (by linarith) (by linarith)) (by norm_num) rfl
  have h5 := h4.near_mul g' (M₀ := 62.3643) (M₀' := 3.4642) (Cₐ := 1219) (b _ _ (by positivity) ((mul_le_mul i1 (by linarith) (by positivity) (by norm_num)).trans
    (by norm_num : (18.0025 : ℝ) * 3.4642 ≤ 62.3643))) (b _ _ (by linarith) (by linarith)) (by norm_num) rfl
  have i := h5.inv (L := 70.9) (M₁ := 0) (Cₐ := 0.2426) (C_b := 0) (F₀ := 1 / (√3 * √3 * e₀ * (√3 + √3) * (√3 + e₀) * (√3 + e₀))) (F₁ := 0) (by norm_num) (by linarith) (by simp) (by norm_num)
    (by norm_num) (by field_simp) (by simp)
  have j : 1 / (√3 * √3 * e₀ * (√3 + √3) * (√3 + e₀) * (√3 + e₀)) ≤ 0.013 := by rw [div_le_iff₀ (by positivity)]; linarith
  have f := top.near_mul i (M₀ := 5.1963) (M₀' := 0.013) (Cₐ := 1.35) (b _ _ (by linarith) (by linarith)) (b _ _ (by positivity) j) (by norm_num) rfl
  have f' := f.one
  rw [mul_one_div, mul_one_div] at f'
  refine ⟨f', by unfold smooth; positivity, ?_⟩
  unfold smooth
  rw [← mul_one_div]
  exact (mul_le_mul (by linarith : 2 * √3 + e₀ ≤ 5.1963) j (by positivity) (by norm_num)).trans (by norm_num)

/-- How far apart the two inner zeros are, in logarithms. -/
theorem Turns.gap_log : 2.5 * β ≤ n - m ∧ |2 * log (n - m) - (log (64 / 9) + log (β * (β + √3 * k)))| ≤ 27 * (β + k) := by
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨g1, g2⟩ := T.small
  obtain ⟨a1, a2⟩ := T.about_a
  obtain ⟨l1, l2⟩ := abs_le.mp T.about_l
  obtain ⟨r1, r2, c1, c2⟩ := T.angle
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  obtain ⟨M1, M2⟩ := T.beside
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have r0 := T.r0
  have S0 := T.S0
  have l0 := T.l0
  have a0 := T.a0
  have c0 := T.c0
  have mn := T.mn
  have ms := T.ms
  have s0 := T.s0
  have s1 := T.s1
  have z0 : 0 ≤ β + k := by linarith
  have rr : r ^ 2 ≤ 0.001 * r := by nlinarith
  have kk : k ^ 2 ≤ 0.001 * k := by nlinarith
  have b (x y : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ y) : |x| ≤ y := by rwa [abs_of_nonneg h1]
  have TS := Twin.near (A := 1) (f₀ := 1 / 2) (f := S) z0 z1 zero_le_one (by rw [abs_le]; constructor <;> linarith)
  have Tm := Twin.near (A := 5.5) (f₀ := 3) (f := m + l) z0 z1 (by norm_num) (by rw [abs_le]; constructor <;> linarith)
  have Tn := Twin.near (A := 5.5) (f₀ := 3) (f := n + l) z0 z1 (by norm_num) (by rw [abs_le]; constructor <;> linarith)
  have To := Twin.near (A := 4.08) (f₀ := 18) (f := 4 * (S + 2 * a + 3 * c)) z0 z1 (by norm_num) (by rw [abs_le]; constructor <;> linarith)
  have e1 := TS.near_mul TS (M₀ := 1 / 2) (M₀' := 1 / 2) (Cₐ := 1.005) (F₀ := 1 / 4) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e2 := e1.near_mul e1 (M₀ := 1 / 4) (M₀' := 1 / 4) (Cₐ := 0.51) (F₀ := 1 / 16) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e3 := e2.near_mul TS (M₀ := 1 / 16) (M₀' := 1 / 2) (Cₐ := 0.321) (F₀ := 1 / 32) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e4 := Tm.near_mul Tn (M₀ := 3) (M₀' := 3) (Cₐ := 33.2) (F₀ := 9) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e5 := e4.near_mul e4 (M₀ := 9) (M₀' := 9) (Cₐ := 604) (F₀ := 81) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e6 := e3.near_mul e5 (M₀ := 1 / 32) (M₀' := 81) (Cₐ := 46) (F₀ := 81 / 32) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  have e7 := e6.inv (L := 2.3) (M₁ := 0) (Cₐ := 8.7) (C_b := 0) (F₀ := 32 / 81) (F₁ := 0) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e8 := To.near_mul e7 (M₀ := 18) (M₀' := 32 / 81) (Cₐ := 158.5) (F₀ := 64 / 9) (b _ _ (by norm_num) le_rfl) (b _ _ (by norm_num) le_rfl) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 * (S + 2 * a + 3 * c) * (1 / (S * S * (S * S) * S * ((m + l) * (n + l) * ((m + l) * (n + l))))) := ⟨_, rfl⟩
  rw [← hκ] at e8
  have big : 0 < β + 3 * √3 * r := by positivity
  have m0 : 0 < m := by linarith
  have n0 : 0 < n := by linarith
  have is : (n - m) ^ 2 = β * (β + 3 * √3 * r) * κ := by
    rw [hκ, mul_one_div, ← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination T.gap
  obtain ⟨κ1, κ2⟩ := abs_le.mp e8.one
  have κ3 : 6.3 ≤ κ := by linarith
  have κ0 : 0 < κ := by linarith
  constructor
  · refine (sq_le_sq₀ (by positivity) (by linarith)).mp ?_
    rw [is]
    have : β * β * 6.3 ≤ β * (β + 3 * √3 * r) * κ := by
      gcongr
      linarith [(by positivity : 0 < 3 * √3 * r)]
    nlinarith [sq_nonneg β]
  · have el : 2 * log (n - m) = log β + log (β + 3 * √3 * r) + log κ := by
      have : log ((n - m) ^ 2) = 2 * log (n - m) := by rw [log_pow]; norm_num
      rw [← this, is, log_mul (by positivity) κ0.ne', log_mul b0.ne' big.ne']
    have h1 : log κ - log (64 / 9) ≤ 26 * (β + k) := by
      rw [← log_div κ0.ne' (by norm_num)]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show κ / (64 / 9) - 1 = (κ - 64 / 9) / (64 / 9) by field_simp, div_le_iff₀ (by norm_num)]
      linarith
    have h2 : log (64 / 9) - log κ ≤ 26 * (β + k) := by
      rw [← log_div (by norm_num) κ0.ne']
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show 64 / 9 / κ - 1 = (64 / 9 - κ) / κ by field_simp, div_le_iff₀ κ0]
      have : 26 * (β + k) * 6.3 ≤ 26 * (β + k) * κ := by gcongr
      linarith
    rw [el, log_mul b0.ne' (by positivity), abs_le]
    constructor <;> linarith

set_option maxHeartbeats 2000000 in
-- Many short steps in one count.
/-- One half of the way: what light turns by from where it turns back out to one over `us`, `0` for far away. The first two terms are the law of the rings, the third is the next one. -/
theorem Turns.leg_law {us : ℝ} (hu : 0 ≤ us) (hu2 : us ≤ 99 / 50) :
    |(∫ y in (0 : ℝ)..√(m - us), 8 * (y ^ 2 + (1 + a / S - m)) /
        ((1 - k ^ 2) * ((y ^ 2 + (2 / (1 + k) - m)) * (y ^ 2 + (2 / (1 - k) - m))) * (√(y ^ 2 + (n - m)) * √(m + l - y ^ 2)))) -
      (log (1 + √3 * k / β) / (2 * k) - √3 / 9 * log (β * (β + √3 * k)) + rest us)| ≤ (β + k) * (75 * log (1 / β) + 60 / (2 - us) ^ 2) := by
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + a / S - 2 / (1 + k)) / (a * √(2 / (1 + k) + l)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(1 + a / S - 2 / (1 - k)) / (a * √(2 / (1 - k) + l)) := ⟨_, rfl⟩
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨g1, g2⟩ := T.small
  obtain ⟨l1, l2⟩ := abs_le.mp T.about_l
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have s0 := T.s0
  have s1 := T.s1
  have ms := T.ms
  have l0 := T.l0
  have z0 : 0 < β + k := by linarith
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have h3 : 0 < 1 - k ^ 2 := by nlinarith
  -- how far up
  obtain ⟨v, hv⟩ : ∃ v, v = 2 - us := ⟨_, rfl⟩
  have v0 : 0.02 ≤ v := by linarith
  have v2 : v ≤ 2 := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(m - us) := ⟨_, rfl⟩
  have Y2 : Y ^ 2 = v - s := by rw [hY, sq_sqrt (by linarith)]; linarith
  have Yv : 0.8 * v ≤ Y ^ 2 := by linarith
  have Y0 : 0 < Y := by rw [hY]; exact sqrt_pos.mpr (by linarith)
  have Ym : Y ^ 2 ≤ 2 := by linarith
  rw [← hY]
  obtain ⟨der, tail⟩ := T.horizons_tail Y0 hP hQ
  have all := T.horizons_end hP hQ
  obtain ⟨b1, b2⟩ := T.gap_log
  obtain ⟨x1, x2, p0, p1, q1, pq, C1⟩ := T.roots
  have smooth_near := fun y (hy : y ^ 2 ≤ m - us) => T.smooth_near hu hy x1 x2
  have C0 := T.front
  have ρ0 : 0 < n - m := by linarith [T.mn]
  have hx2 : √(2 / (1 + k) + l) ^ 2 = 2 / (1 + k) + l := sq_sqrt (by positivity)
  have hx2' : √(2 / (1 - k) + l) ^ 2 = 2 / (1 - k) + l := sq_sqrt (by positivity)
  have hlt : 2 / (1 + k) - m < 2 / (1 - k) - m := by
    have : 0 < 4 * k / (1 - k ^ 2) := by positivity
    linarith
  have px : ∀ e, √(2 / (1 + k) + l) ^ 2 - (m + l - e) = e + (2 / (1 + k) - m) := fun e => by rw [hx2]; ring
  have px' : ∀ e, √(2 / (1 - k) + l) ^ 2 - (m + l - e) = e + (2 / (1 - k) - m) := fun e => by rw [hx2']; ring
  generalize √(2 / (1 + k) + l) = x at *
  generalize √(2 / (1 - k) + l) = x' at *
  generalize 2 / (1 + k) - m = p at *
  generalize 2 / (1 - k) - m = q at *
  generalize 1 + a / S - m = C at *
  generalize n - m = ρ at *
  have X : 1.72 ≤ x := by linarith [(abs_le.mp x1).1]
  have X' : 1.72 ≤ x' := by linarith [(abs_le.mp x2).1]
  have x0 : 0 < x := by linarith
  have x0' : 0 < x' := by linarith
  have q0' : 0 < q := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (x * x' * (x + x')) := ⟨_, rfl⟩
  have big : 8 / (1 - k ^ 2) ≤ 8 + 0.01 * k := by rw [div_le_iff₀ h3]; nlinarith
  have low : 8 ≤ 8 / (1 - k ^ 2) := by rw [le_div_iff₀ h3]; nlinarith
  have big' : 8 / (1 - k ^ 2) ≤ 8.001 := by linarith
  have eK : ∀ A B : ℝ, 8 * A / ((1 - k ^ 2) * B) = 8 / (1 - k ^ 2) * (A / B) := fun A B => by rw [mul_div_mul_comm]
  have inn : ∀ y ∈ Icc 0 Y, y ^ 2 ≤ m - us := fun y hy => (pow_le_pow_left₀ hy.1 hy.2 2).trans (by linarith)
  -- the three parts
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun y => (x + x' + √(m + l - y ^ 2)) / (x * x' * √(m + l - y ^ 2) * (x + x') * (x + √(m + l - y ^ 2)) * (x' + √(m + l - y ^ 2))) := ⟨_, rfl⟩
  have Hy : ∀ y, (x + x' + √(m + l - y ^ 2)) / (x * x' * √(m + l - y ^ 2) * (x + x') * (x + √(m + l - y ^ 2)) * (x' + √(m + l - y ^ 2))) = H y := fun y => by rw [hH]
  have cH : ContinuousOn H (uIcc 0 Y) := by
    rw [uIcc_of_le Y0.le, hH]
    refine fun y hy => ContinuousAt.continuousWithinAt ?_
    have e0 : 0 < √(m + l - y ^ 2) := sqrt_pos.mpr (by linarith [inn y hy])
    have c0 : ContinuousAt (fun y : ℝ => √(m + l - y ^ 2)) y := by fun_prop
    have c1 : ContinuousAt (fun y : ℝ => x + x' + √(m + l - y ^ 2)) y := continuousAt_const.add c0
    have c2 : ContinuousAt (fun y : ℝ => x * x' * √(m + l - y ^ 2) * (x + x') * (x + √(m + l - y ^ 2)) * (x' + √(m + l - y ^ 2))) y :=
      (((continuousAt_const.mul c0).mul continuousAt_const).mul (continuousAt_const.add c0)).mul (continuousAt_const.add c0)
    exact c1.div c2 (by positivity)
  have parts : ∀ y ∈ uIcc 0 Y, 8 * (y ^ 2 + C) / ((1 - k ^ 2) * ((y ^ 2 + p) * (y ^ 2 + q)) * (√(y ^ 2 + ρ) * √(m + l - y ^ 2))) =
      8 / (1 - k ^ 2) * (((C - p) / x / (y ^ 2 + p) + (q - C) / x' / (y ^ 2 + q)) / (q - p)) / √(y ^ 2 + ρ) + 8 / (1 - k ^ 2) * (t * (1 / √(y ^ 2 + ρ))) +
        8 / (1 - k ^ 2) * ((y ^ 2 + C) / √(y ^ 2 + ρ) * H y) := fun y hy => by
    rw [uIcc_of_le Y0.le] at hy
    have e0 : 0 < √(m + l - y ^ 2) := sqrt_pos.mpr (by linarith [inn y hy])
    have e2 : √(m + l - y ^ 2) ^ 2 = m + l - y ^ 2 := sq_sqrt (by linarith [inn y hy])
    have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
    have w1 : 0 < y ^ 2 + p := by positivity
    have w2 : 0 < y ^ 2 + q := by positivity
    have three := three_parts (C := C) x0 x0' e0 (by rw [e2]; exact px _) (by rw [e2]; exact px' _) w1 hlt
    rw [Hy, ← ht] at three
    have : 8 * (y ^ 2 + C) / ((1 - k ^ 2) * ((y ^ 2 + p) * (y ^ 2 + q)) * (√(y ^ 2 + ρ) * √(m + l - y ^ 2))) =
        8 / (1 - k ^ 2) * ((y ^ 2 + C) / ((y ^ 2 + p) * (y ^ 2 + q) * √(m + l - y ^ 2))) / √(y ^ 2 + ρ) := by field_simp
    rw [this, ← three]
    ring
  have cw : ∀ d : ℝ, Continuous fun y : ℝ => y ^ 2 + d := fun d => (continuous_pow 2).add continuous_const
  have i1 : IntervalIntegrable (fun y => 8 / (1 - k ^ 2) * (((C - p) / x / (y ^ 2 + p) + (q - C) / x' / (y ^ 2 + q)) / (q - p)) / √(y ^ 2 + ρ)) volume 0 Y := by
    refine Continuous.intervalIntegrable ?_ _ _
    have d1 : Continuous fun y : ℝ => (C - p) / x / (y ^ 2 + p) := continuous_const.div (cw p) fun y => (by positivity : y ^ 2 + p ≠ 0)
    have d2 : Continuous fun y : ℝ => (q - C) / x' / (y ^ 2 + q) := continuous_const.div (cw q) fun y => (by positivity : y ^ 2 + q ≠ 0)
    exact (((d1.add d2).div_const (q - p)).const_mul (8 / (1 - k ^ 2))).div (cw ρ).sqrt fun y => (sqrt_pos.mpr (by positivity : 0 < y ^ 2 + ρ)).ne'
  have c2 : Continuous fun y : ℝ => 1 / √(y ^ 2 + ρ) := continuous_const.div (cw ρ).sqrt fun y => (sqrt_pos.mpr (by positivity : 0 < y ^ 2 + ρ)).ne'
  have i2 : IntervalIntegrable (fun y => 8 / (1 - k ^ 2) * (t * (1 / √(y ^ 2 + ρ)))) volume 0 Y := ((c2.const_mul t).const_mul _).intervalIntegrable _ _
  have c3 : ContinuousOn (fun y => (y ^ 2 + C) / √(y ^ 2 + ρ) * H y) (uIcc 0 Y) :=
    (Continuous.continuousOn ((cw C).div (cw ρ).sqrt fun y => (sqrt_pos.mpr (by positivity : 0 < y ^ 2 + ρ)).ne')).mul cH
  have i3 : IntervalIntegrable (fun y => 8 / (1 - k ^ 2) * ((y ^ 2 + C) / √(y ^ 2 + ρ) * H y)) volume 0 Y := (c3.const_smul (8 / (1 - k ^ 2))).intervalIntegrable
  have g : ∫ y in (0 : ℝ)..Y, 1 / √(y ^ 2 + ρ) = log (Y + √(Y ^ 2 + ρ)) - log √ρ := by
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => turn_deriv ρ0 y) (c2.intervalIntegrable _ _)]
    norm_num
  have n0 : reach p ρ P 0 + reach q ρ Q 0 = 0 := by rw [Pole.zero, Pole.zero, add_zero]
  rw [integral_congr parts, integral_add (i1.add i2) i3, integral_add i1 i2, integral_eq_sub_of_hasDerivAt (fun y _ => der y) i1, n0, mul_zero, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, g]
  generalize a / k * (reach p ρ P Y + reach q ρ Q Y) = N at *
  generalize a / k * (log (p + P) - log (p - P) + (log (q + Q) - log (q - Q))) = N' at *
  -- the middle one
  obtain ⟨G, hG⟩ : ∃ G, G = log (Y + √(Y ^ 2 + ρ)) - log √ρ := ⟨_, rfl⟩
  have rs : √(Y ^ 2 + ρ) ^ 2 = Y ^ 2 + ρ := sq_sqrt (by positivity)
  have rs0 : 0 < √(Y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
  have rs1 : Y ≤ √(Y ^ 2 + ρ) := le_sqrt_of_sq_le (by linarith)
  have lρ : log √ρ = log ρ / 2 := log_sqrt ρ0.le
  have G1 : log (2 * Y) ≤ log (Y + √(Y ^ 2 + ρ)) := log_le_log (by positivity) (by linarith)
  have G2 : log (Y + √(Y ^ 2 + ρ)) - log (2 * Y) ≤ 0.88 * (β + k) / v := by
    have := log_le_sub_one_of_pos (div_pos (by positivity : 0 < Y + √(Y ^ 2 + ρ)) (by positivity : 0 < 2 * Y))
    rw [log_div (by positivity) (by positivity)] at this
    refine this.trans ?_
    have e : (Y + √(Y ^ 2 + ρ)) / (2 * Y) - 1 = ρ / (2 * Y * (√(Y ^ 2 + ρ) + Y)) := by field_simp; linear_combination rs
    rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
    have f1 : 2 * Y * (Y + Y) ≤ 2 * Y * (√(Y ^ 2 + ρ) + Y) := by gcongr
    have f2 : 3.2 * v ≤ 2 * Y * (√(Y ^ 2 + ρ) + Y) := by linarith
    calc ρ * v ≤ 2.8 * (β + k) * v := by gcongr
      _ ≤ 0.88 * (β + k) * (3.2 * v) := by have : 0 ≤ (β + k) * v := by positivity
                                           linarith
      _ ≤ _ := by gcongr
  have L5 : 5 ≤ log (1 / β) := by
    rw [le_log_iff_exp_le (by positivity)]
    have e : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
    have f : exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5
    have g : (200 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ b0]; linarith
    rw [e]
    refine f.trans (le_trans ?_ g)
    norm_num
  have L0 : log (1 / β) = -log β := by rw [one_div, log_inv]
  have Yl : Y ≤ 1.4143 := by
    refine (sq_le_sq₀ Y0.le (by norm_num)).mp ?_
    norm_num; linarith
  have rs2 : √(Y ^ 2 + ρ) ≤ 1.43 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
  have G0 : 0 ≤ G := by
    rw [hG, sub_nonneg]
    refine log_le_log (sqrt_pos.mpr ρ0) ?_
    have : √ρ ≤ √(Y ^ 2 + ρ) := sqrt_le_sqrt (by linarith [sq_nonneg Y])
    linarith
  have G3 : G ≤ log (1 / β) := by
    have a1 : log (Y + √(Y ^ 2 + ρ)) ≤ 2 := by
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      linarith
    have a2 : log β ≤ log ρ := log_le_log b0 (by linarith)
    rw [hG, lρ, L0]
    linarith
  rw [← hG]
  -- the smooth one
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ y in (0 : ℝ)..Y, y * smooth √(3 - y ^ 2) := ⟨_, rfl⟩
  have cs : ∀ Z, Z ^ 2 ≤ 2 → 0 ≤ Z → ContinuousOn (fun y => y * smooth √(3 - y ^ 2)) (Icc 0 Z) := fun Z hZ Z0 => by
    refine fun y hy => (smooth_way ?_).continuousWithinAt
    have : y ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    linarith
  have i4 : IntervalIntegrable (fun y => y * smooth √(3 - y ^ 2)) volume 0 Y := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le Y0.le]; exact cs Y Ym Y0.le)
  have R1 : |(∫ y in (0 : ℝ)..Y, (y ^ 2 + C) / √(y ^ 2 + ρ) * H y) - J| ≤ 0.31 * (β + k) * G + 1.35 * (β + k) := by
    rw [hJ, ← integral_sub c3.intervalIntegrable i4]
    have l1 : Continuous fun y : ℝ => 0.31 * (β + k) * (1 / √(y ^ 2 + ρ)) := c2.const_mul _
    have l2 : Continuous fun y : ℝ => 1.35 * (β + k) * y := continuous_const.mul continuous_id'
    have ib : IntervalIntegrable (fun y => 0.31 * (β + k) * (1 / √(y ^ 2 + ρ)) + 1.35 * (β + k) * y) volume 0 Y := (l1.add l2).intervalIntegrable _ _
    have mono := integral_mono_on Y0.le ((c3.intervalIntegrable.sub i4).abs) ib fun y hy => ?_
    · refine (abs_integral_le_integral_abs Y0.le).trans (mono.trans ?_)
      rw [integral_add (l1.intervalIntegrable _ _) (l2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, g, ← hG, integral_id]
      have : 1.35 * (β + k) * ((Y ^ 2 - 0 ^ 2) / 2) ≤ 1.35 * (β + k) * 1 := by gcongr; linarith
      linarith
    · obtain ⟨m1, m2, m3⟩ := smooth_near y (inn y hy)
      rw [Hy] at m1
      have y0 := hy.1
      have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
      have s2 : √(y ^ 2 + ρ) ^ 2 = y ^ 2 + ρ := sq_sqrt (by positivity)
      have ys : y ≤ √(y ^ 2 + ρ) := le_sqrt_of_sq_le (by linarith)
      have j1 : y ^ 2 ≤ y * √(y ^ 2 + ρ) := by
        have := mul_le_mul_of_nonneg_left ys y0
        linarith
      have j2 : y * √(y ^ 2 + ρ) ≤ y ^ 2 + ρ := by
        have := mul_le_mul_of_nonneg_right ys s0.le
        linarith
      have e : (y ^ 2 + C) / √(y ^ 2 + ρ) * H y - y * smooth √(3 - y ^ 2) =
          (y ^ 2 + C - y * √(y ^ 2 + ρ)) * (1 / √(y ^ 2 + ρ)) * H y + y * (H y - smooth √(3 - y ^ 2)) := by field_simp; ring
      have H1 : |H y| ≤ 0.075 := by
        have := abs_add_le (H y - smooth √(3 - y ^ 2)) (smooth √(3 - y ^ 2))
        rw [sub_add_cancel, abs_of_nonneg m2] at this
        linarith
      have f1 : |y ^ 2 + C - y * √(y ^ 2 + ρ)| ≤ 4.1 * (β + k) := by rw [abs_le]; constructor <;> linarith
      change |(y ^ 2 + C) / √(y ^ 2 + ρ) * H y - y * smooth √(3 - y ^ 2)| ≤ _
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul y, abs_of_nonneg y0, abs_of_pos (by positivity : 0 < 1 / √(y ^ 2 + ρ))]
      have f2 : |y ^ 2 + C - y * √(y ^ 2 + ρ)| * (1 / √(y ^ 2 + ρ)) * |H y| ≤ 4.1 * (β + k) * (1 / √(y ^ 2 + ρ)) * 0.075 := by gcongr
      have f3 : y * |H y - smooth √(3 - y ^ 2)| ≤ y * (1.35 * (β + k)) := by gcongr
      have f4 : 0 ≤ (β + k) * (1 / √(y ^ 2 + ρ)) := by positivity
      linarith
  -- and as far up as light goes
  have V0 : 0 < √v := sqrt_pos.mpr (by linarith)
  have V2 : √v ^ 2 = v := sq_sqrt (by linarith)
  have YV : Y ≤ √v := le_sqrt_of_sq_le (by linarith)
  have cV := cs √v (by rw [V2]; exact v2) V0.le
  have sb : ∀ y ∈ Icc 0 √v, 0 ≤ y * smooth √(3 - y ^ 2) ∧ y * smooth √(3 - y ^ 2) ≤ 0.068 * y := fun y hy => by
    have y2 : y ^ 2 ≤ 2 := (pow_le_pow_left₀ hy.1 hy.2 2).trans (by rw [V2]; exact v2)
    have e1 : 1 ≤ √(3 - y ^ 2) := le_sqrt_of_sq_le (by linarith)
    have e2 : √(3 - y ^ 2) ≤ √3 := sqrt_le_sqrt (by linarith [sq_nonneg y])
    have y0 := hy.1
    have : smooth √(3 - y ^ 2) ≤ 0.068 := by
      unfold smooth
      generalize √(3 - y ^ 2) = e at *
      rw [div_le_iff₀ (by positivity)]
      have : (77 : ℝ) ≤ √3 * √3 * e * (√3 + √3) * (√3 + e) * (√3 + e) := by
        calc (77 : ℝ) ≤ 1.732 * 1.732 * 1 * (1.732 + 1.732) * (1.732 + 1) * (1.732 + 1) := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have p : 0 ≤ smooth √(3 - y ^ 2) := by unfold smooth; positivity
    exact ⟨by positivity, by rw [mul_comm]; gcongr⟩
  have ia : IntervalIntegrable (fun y => y * smooth √(3 - y ^ 2)) volume Y √v :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le YV]; exact cV.mono (Icc_subset_Icc_left Y0.le))
  have line : ∀ x y : ℝ, IntervalIntegrable (fun y => 0.068 * y) volume x y := fun x y => (continuous_const.mul continuous_id').intervalIntegrable _ _
  have J1 : 0 ≤ J := by rw [hJ]; exact integral_nonneg Y0.le fun y hy => (sb y ⟨hy.1, hy.2.trans YV⟩).1
  have J2 : J ≤ 0.068 := by
    rw [hJ]
    refine (integral_mono_on Y0.le i4 (line _ _) fun y hy => (sb y ⟨hy.1, hy.2.trans YV⟩).2).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    linarith
  obtain ⟨J', hJ'⟩ : ∃ J', J' = ∫ y in (0 : ℝ)..√v, y * smooth √(3 - y ^ 2) := ⟨_, rfl⟩
  have J3 : 0 ≤ J' - J ∧ J' - J ≤ 0.034 * s := by
    rw [hJ, hJ', ← integral_add_adjacent_intervals i4 ia, add_sub_cancel_left]
    refine ⟨integral_nonneg YV fun y hy => (sb y ⟨Y0.le.trans hy.1, hy.2⟩).1, ?_⟩
    refine (integral_mono_on YV ia (line _ _) fun y hy => (sb y ⟨Y0.le.trans hy.1, hy.2⟩).2).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    linarith
  rw [smooth_sum V0.le (by rw [V2]; exact v2), V2, show 3 - v = 1 + us by rw [hv]; ring] at hJ'
  -- the constant
  have ls : log (√3 + √3) = log 12 / 2 := by
    rw [show √3 + √3 = √12 by rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]; ring, log_sqrt (by norm_num)]
  have l18 : log (18 * v) = 2 * log 2 + log v + log 12 - log (64 / 9) / 2 := by
    have e1 : log (64 / 9 : ℝ) = 2 * log (8 / 3) := by rw [show (64 / 9 : ℝ) = (8 / 3) ^ 2 by norm_num, log_pow]; norm_num
    have e2 : 2 * log (2 : ℝ) = log 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    rw [e1, e2, mul_div_cancel_left₀ _ two_ne_zero, ← log_mul (by norm_num) (by linarith), ← log_mul (by positivity) (by norm_num), ← log_div (by positivity) (by norm_num)]
    congr 1
    ring
  have half : √3 / (√3 + √3) = 1 / 2 := by field_simp; norm_num
  have i9 : 1 / (6 * √3) = √3 / 18 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination -6 * q2
  have rest' : rest us = 8 * √3 / 9 + 4 * √3 / 9 * (log 2 + log v / 2 - log (64 / 9) / 4) - 4 * √3 / (3 * v) + 8 * J' := by
    unfold rest
    rw [hJ', ls, half, ← hv, l18, div_eq_mul_one_div _ (6 * √3), i9]
    ring
  have l2Y : log (2 * Y) = log 2 + log (Y ^ 2) / 2 := by rw [log_mul two_ne_zero Y0.ne', log_pow]; norm_num
  have Yw1 : log (Y ^ 2) ≤ log v := log_le_log (by positivity) (by linarith)
  have Yw2 : log v - log (Y ^ 2) ≤ 5.13 * (β + k) / v := by
    rw [← log_div (by linarith) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [show v / Y ^ 2 - 1 = s / Y ^ 2 by rw [div_sub_one (by positivity), Y2]; ring, div_le_div_iff₀ (by positivity) (by linarith)]
    calc s * v ≤ 4.1 * (β + k) * v := by gcongr
      _ ≤ 5.13 * (β + k) * (0.8 * v) := by have : 0 ≤ (β + k) * v := by positivity
                                           linarith
      _ ≤ _ := by gcongr
  -- what goes with the place
  have iv : 1 / v ≤ 2 / v ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have U0 : 0 ≤ (β + k) / v ^ 2 := by positivity
  have iv' : (β + k) / v ≤ 2 * ((β + k) / v ^ 2) := by
    have := mul_le_mul_of_nonneg_left iv z0.le
    calc _ = (β + k) * (1 / v) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have Yi : 1 / Y ^ 2 ≤ 1.25 * (1 / v) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]; linarith
  have t1 : 8.1 * (β + k) / (2 * Y ^ 2) ≤ 10.2 * ((β + k) / v ^ 2) := by
    calc _ = 4.05 * (β + k) * (1 / Y ^ 2) := by field_simp; norm_num
      _ ≤ 4.05 * (β + k) * (1.25 * (1 / v)) := by gcongr
      _ = 5.0625 * ((β + k) / v) := by ring
      _ ≤ _ := by linarith
  have t2 : 75.5 * (β + k) / (4 * Y ^ 4) ≤ 29.5 * ((β + k) / v ^ 2) := by
    calc _ = 18.875 * (β + k) * (1 / Y ^ 2) ^ 2 := by field_simp; norm_num
      _ ≤ 18.875 * (β + k) * (1.25 * (1 / v)) ^ 2 := by gcongr
      _ = 29.4921875 * ((β + k) / v ^ 2) := by field_simp; norm_num
      _ ≤ _ := by linarith
  have t3 : 0 ≤ 8 * √3 / 3 / (2 * Y ^ 2) - 4 * √3 / (3 * v) ∧ 8 * √3 / 3 / (2 * Y ^ 2) - 4 * √3 / (3 * v) ≤ 11.9 * ((β + k) / v ^ 2) := by
    have v0' : 0 < v := by linarith
    have e : 8 * √3 / 3 / (2 * Y ^ 2) - 4 * √3 / (3 * v) = 4 * √3 / 3 * s * (1 / Y ^ 2) * (1 / v) := by
      have : s = v - Y ^ 2 := by linarith
      rw [this]; field_simp; ring
    rw [e]
    refine ⟨by positivity, ?_⟩
    calc _ ≤ 2.3095 * (4.1 * (β + k)) * (1.25 * (1 / v)) * (1 / v) := by gcongr; linarith
      _ = 11.8361875 * ((β + k) / v ^ 2) := by field_simp; norm_num
      _ ≤ _ := by linarith
  have tt : |t - √3 / 18| ≤ 0.18 * (β + k) := by
    have Tx := Twin.near z0.le z1 zero_le_one x1
    have Tx' := Twin.near z0.le z1 zero_le_one x2
    have b (x y : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ y) : |x| ≤ y := by rwa [abs_of_nonneg h1]
    have sum := (Tx.add Tx' (Cₐ := 2) (C_b := 0) (F₀ := √3 + √3) (F₁ := 0) (by norm_num) (by norm_num) rfl (by norm_num))
    have h1 := Tx.near_mul Tx' (M₀ := 1.7321) (M₀' := 1.7321) (Cₐ := 3.48) (F₀ := 3) (b _ _ q0.le hi) (b _ _ q0.le hi) (by norm_num) (by rw [← pow_two, q2])
    have h2 := h1.near_mul sum (M₀ := 3) (M₀' := 3.4642) (Cₐ := 18.1) (F₀ := 6 * √3) (b _ _ (by norm_num) le_rfl) (b _ _ (by linarith) (by linarith)) (by norm_num) (by ring)
    have i := h2.inv (L := 10.3) (M₁ := 0) (Cₐ := 0.18) (C_b := 0) (F₀ := √3 / 18) (F₁ := 0) (by norm_num) (by linarith) (by simp) (by norm_num) (by norm_num)
      (by linear_combination q2 / 3) (by simp)
    rw [ht]
    exact i.one
  -- all of it
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 + √3 * k / β) / (2 * k) := ⟨_, rfl⟩
  rw [← hL] at all ⊢
  have target : (β + k) * (75 * log (1 / β) + 60 / v ^ 2) = 75 * ((β + k) * log (1 / β)) + 60 * ((β + k) / v ^ 2) := by ring
  rw [← hv, target, rest', ← hJ] at *
  generalize (∫ y in (0 : ℝ)..Y, (y ^ 2 + C) / √(y ^ 2 + ρ) * H y) = I at *
  generalize 8 / (1 - k ^ 2) = K at *
  generalize (β + k) / v ^ 2 = U at *
  have zL : 0 ≤ (β + k) * log (1 / β) := by positivity
  have z5 : 5 * (β + k) ≤ (β + k) * log (1 / β) := by nlinarith
  have zG : (β + k) * G ≤ (β + k) * log (1 / β) := by gcongr
  have zG0 : 0 ≤ (β + k) * G := by positivity
  have kL : k * log (1 / β) ≤ (β + k) * log (1 / β) := by gcongr; linarith
  have c1 : |(K * t - 4 * √3 / 9) * G| ≤ 1.5 * ((β + k) * G) := by
    have : K * t - 4 * √3 / 9 = K * (t - √3 / 18) + (K - 8) * (√3 / 18) := by ring
    have f1 : |K * (t - √3 / 18)| ≤ 8.001 * (0.18 * (β + k)) := by rw [abs_mul, abs_of_pos (by linarith : 0 < K)]; gcongr
    have f2 : |(K - 8) * (√3 / 18)| ≤ 0.01 * k * 1 := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ K - 8), abs_of_pos (by positivity : 0 < √3 / 18)]; gcongr <;> linarith
    have f3 : |K * t - 4 * √3 / 9| ≤ 1.5 * (β + k) := by rw [this]; linarith [abs_add_le (K * (t - √3 / 18)) ((K - 8) * (√3 / 18))]
    rw [abs_mul, abs_of_nonneg G0]
    calc _ ≤ 1.5 * (β + k) * G := by gcongr
      _ = _ := by ring
  have c2' : |K * (I - J)| ≤ 2.5 * ((β + k) * G) + 11 * (β + k) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < K)]
    calc _ ≤ 8.001 * (0.31 * (β + k) * G + 1.35 * (β + k)) := by gcongr
      _ ≤ _ := by linarith
  have c3' : 0 ≤ (K - 8) * J ∧ (K - 8) * J ≤ 0.01 * (β + k) := by
    have k8 : 0 ≤ K - 8 := by linarith
    refine ⟨by positivity, ?_⟩
    calc _ ≤ 0.01 * k * 1 := by gcongr <;> linarith
      _ ≤ _ := by linarith
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = log 2 + log v / 2 - log (64 / 9) / 4 - log (β * (β + √3 * k)) / 4 := ⟨_, rfl⟩
  have c4 : |G - g0| ≤ 3.5 * (2 * U) + 6.75 * (β + k) := by
    obtain ⟨d1, d2⟩ := abs_le.mp b2
    have w1 : 0.88 * (β + k) / v ≤ 0.88 * (2 * U) := by rw [mul_div_assoc]; gcongr
    have w2 : 5.13 * (β + k) / v ≤ 5.13 * (2 * U) := by rw [mul_div_assoc]; gcongr
    rw [hG, hg0, lρ, abs_le]
    constructor <;> linarith
  have c5 : |4 * √3 / 9 * (G - g0)| ≤ 5.5 * U + 5.3 * (β + k) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * √3 / 9)]
    calc _ ≤ 0.77 * (3.5 * (2 * U) + 6.75 * (β + k)) := by gcongr; linarith
      _ ≤ _ := by linarith
  have e : N + K * (t * G) + K * I - (L - √3 / 9 * log (β * (β + √3 * k)) + (8 * √3 / 9 + 4 * √3 / 9 * (log 2 + log v / 2 - log (64 / 9) / 4) - 4 * √3 / (3 * v) + 8 * J')) =
      (N' - (L + 8 * √3 / 9)) - (N' - (N + 8 * √3 / 3 / (2 * Y ^ 2))) - (8 * √3 / 3 / (2 * Y ^ 2) - 4 * √3 / (3 * v)) + (K * t - 4 * √3 / 9) * G + 4 * √3 / 9 * (G - g0) +
        K * (I - J) + (K - 8) * J - 8 * (J' - J) := by rw [hg0]; ring
  rw [e]
  obtain ⟨y1, y2⟩ := abs_le.mp all
  obtain ⟨y3, y4⟩ := abs_le.mp tail
  obtain ⟨y5, y6⟩ := abs_le.mp c1
  obtain ⟨y7, y8⟩ := abs_le.mp c2'
  obtain ⟨y9, y10⟩ := abs_le.mp c5
  rw [abs_le]
  constructor <;> linarith [t3.1, t3.2, c3'.1, c3'.2, J3.1, J3.2]

end

end BlackHole.Between
