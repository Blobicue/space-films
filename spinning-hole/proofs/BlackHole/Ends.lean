import BlackHole.Parts

/-!
How far off each of the three parts is from what it comes to for the fastest hole and light at the edge of the dark.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- If something grows no faster than this from `Y` on, it ends no higher than this. -/
theorem end_below {f f' : ℝ → ℝ} {F A B Y : ℝ} (hY : 0 < Y) (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hf : Tendsto f atTop (𝓝 F))
    (h : ∀ y, 0 < y → f' y ≤ A / y ^ 3 + B / y ^ 5) : F ≤ f Y + A / (2 * Y ^ 2) + B / (4 * Y ^ 4) := by
  have dd : ∀ y, 0 < y → HasDerivAt (fun y => f y + A / 2 / y ^ 2 + B / 4 / y ^ 4) (f' y - (A / y ^ 3 + B / y ^ 5)) y := fun y hy => by
    have p2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have p4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
    refine (((hd y hy).add ((hasDerivAt_const y (A / 2)).div p2 (by positivity))).add ((hasDerivAt_const y (B / 4)).div p4 (by positivity))).congr_deriv ?_
    field_simp
    ring
  have anti : AntitoneOn (fun y => f y + A / 2 / y ^ 2 + B / 4 / y ^ 4) (Ici Y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici Y) (fun y hy => (dd y (hY.trans_le hy)).continuousAt.continuousWithinAt) ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (dd y (hY.trans hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(dd y (hY.trans hy)).deriv]
      linarith [h y (hY.trans hy)]
  have t : Tendsto (fun y => f y + A / 2 / y ^ 2 + B / 4 / y ^ 4) atTop (𝓝 (F + 0 + 0)) := by
    have z (c : ℝ) (n : ℕ) (hn : n ≠ 0) : Tendsto (fun y : ℝ => c / y ^ n) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) hn)).const_mul c
      simpa [div_eq_mul_inv, Function.comp_def] using this
    exact (hf.add (z _ 2 two_ne_zero)).add (z _ 4 four_ne_zero)
  have e : F + 0 + 0 ≤ f Y + A / 2 / Y ^ 2 + B / 4 / Y ^ 4 := by
    refine le_of_tendsto t ?_
    filter_upwards [eventually_ge_atTop Y] with y hy
    exact anti (mem_Ici.mpr le_rfl) hy hy
  rw [div_div, div_div] at e
  linarith

/-- And so from both sides. -/
theorem end_near {f f' : ℝ → ℝ} {F A B D Y : ℝ} (hY : 0 < Y) (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hf : Tendsto f atTop (𝓝 F))
    (h : ∀ y, 0 < y → |f' y - D / y ^ 3| ≤ A / y ^ 3 + B / y ^ 5) : |F - (f Y + D / (2 * Y ^ 2))| ≤ A / (2 * Y ^ 2) + B / (4 * Y ^ 4) := by
  have u := end_below (A := D + A) (B := B) hY hd hf fun y hy => by
    have := (abs_le.mp (h y hy)).2
    rw [add_div]; linarith
  have l := end_below (A := -D + A) (B := B) hY (fun y hy => (hd y hy).neg) hf.neg fun y hy => by
    have := (abs_le.mp (h y hy)).1
    rw [add_div, neg_div]; linarith
  rw [add_div] at u
  rw [add_div, neg_div] at l
  simp only [Pi.neg_apply] at l
  rw [abs_le]
  constructor <;> linarith

/-- The logarithm that only the place has part in where light turns back. -/
theorem turn_deriv {ρ : ℝ} (h : 0 < ρ) (y : ℝ) : HasDerivAt (fun y => log (y + √(y ^ 2 + ρ))) (1 / √(y ^ 2 + ρ)) y := by
  have r0 : 0 < y ^ 2 + ρ := by positivity
  have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr r0
  have big : 0 < y + √(y ^ 2 + ρ) := by
    have : |y| < √(y ^ 2 + ρ) := by rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    linarith [neg_abs_le y]
  have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have both : HasDerivAt (fun y => y + √(y ^ 2 + ρ)) (1 + 2 * y / (2 * √(y ^ 2 + ρ))) y := (hasDerivAt_id' y).add ((sq.add_const ρ).sqrt r0.ne')
  refine (both.log big.ne').congr_deriv ?_
  rw [div_eq_div_iff big.ne' s0.ne']
  field_simp
  ring

/-- The smooth rest, for the fastest hole and light at the edge, with `e` for `√(1 + u)`. -/
noncomputable def smooth (e : ℝ) : ℝ := (2 * √3 + e) / (√3 * √3 * e * (√3 + √3) * (√3 + e) * (√3 + e))

theorem smooth_at {e : ℝ} (h : 0 < e) : ContinuousAt smooth e := by
  have q0 := root_three.1
  have c1 : ContinuousAt (fun e : ℝ => 2 * √3 + e) e := by fun_prop
  have c2 : ContinuousAt (fun e : ℝ => √3 * √3 * e * (√3 + √3) * (√3 + e) * (√3 + e)) e := by fun_prop
  exact c1.div c2 (by positivity)

theorem smooth_way {y : ℝ} (h : 0 < 3 - y ^ 2) : ContinuousAt (fun y => y * smooth √(3 - y ^ 2)) y := by
  have c : ContinuousAt (fun y : ℝ => √(3 - y ^ 2)) y := by fun_prop
  exact continuousAt_id.mul (ContinuousAt.comp (g := smooth) (f := fun y : ℝ => √(3 - y ^ 2)) (smooth_at (sqrt_pos.mpr h)) c)

theorem smooth_sum {Y : ℝ} (Y0 : 0 ≤ Y) (Y2 : Y ^ 2 ≤ 2) : ∫ y in (0 : ℝ)..Y, y * smooth √(3 - y ^ 2) =
    (log (√3 + √3) - √3 / (√3 + √3) - (log (√3 + √(3 - Y ^ 2)) - √3 / (√3 + √(3 - Y ^ 2)))) / (6 * √3) := by
  obtain ⟨q0, q2, _, _⟩ := root_three
  have inn : ∀ y ∈ uIcc 0 Y, 0 < 3 - y ^ 2 := fun y hy => by
    rw [uIcc_of_le Y0] at hy
    have := pow_le_pow_left₀ hy.1 hy.2 2
    linarith
  have d : ∀ y ∈ uIcc 0 Y, HasDerivAt (fun y => -(log (√3 + √(3 - y ^ 2)) - √3 / (√3 + √(3 - y ^ 2))) / (6 * √3)) (y * smooth √(3 - y ^ 2)) y := fun y hy => by
    have p := inn y hy
    have e0 : 0 < √(3 - y ^ 2) := sqrt_pos.mpr p
    have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hs := ((sq.const_sub 3).sqrt p.ne').const_add √3
    have hp : √3 + √(3 - y ^ 2) ≠ 0 := by positivity
    refine (((hs.log hp).sub ((hasDerivAt_const y √3).div hs hp)).neg.div_const (6 * √3)).congr_deriv ?_
    unfold smooth
    generalize √(3 - y ^ 2) = e at *
    field_simp
    ring_nf
    rw [show √3 ^ 3 = 3 * √3 by rw [pow_succ, q2], q2]
    ring
  have c : ContinuousOn (fun y => y * smooth √(3 - y ^ 2)) (uIcc 0 Y) := by
    exact fun y hy => (smooth_way (inn y hy)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  norm_num
  ring

/-- A product against one that it nearly is. -/
theorem squeeze {w a b c : ℝ} (w0 : 0 < w) (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) : (w + a) * (w + b) * (w + c) * (w - (a + b + c)) ≤ w ^ 4 := by
  have : 0 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) * w ^ 2 + ((a + b + c) * (a * b + b * c + c * a) - a * b * c) * w + (a + b + c) * (a * b * c) := by
    have : 0 ≤ (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
      have : (a + b + c) * (a * b + b * c + c * a) - a * b * c = a * a * b + a * c * a + b * (a * b + b * c + c * a) + c * (a * b + b * c + c * a) := by ring
      rw [this]; positivity
    positivity
  nlinarith

section
variable {a S m n l k r c β s : ℝ} (T : Turns a S m n l k r c β s)
include T

theorem Turns.cubes : r ^ 3 ≤ 0.0371 * k ^ 3 := by
  have k0 := T.k0
  have r0 := T.r0
  have r1 := T.angle.1
  have := pow_le_pow_left₀ r0.le r1 3
  have e : (0.3334 * k) ^ 3 = 0.3334 ^ 3 * k ^ 3 := by ring
  have : 0 < k ^ 3 := by positivity
  norm_num at e this ⊢
  nlinarith

/-- The edge's likeness on the other side is as good as `√3 k` away. -/
theorem Turns.beside : log (β + √3 * k) ≤ log (β + 3 * √3 * r) ∧ log (β + 3 * √3 * r) - log (β + √3 * k) ≤ 0.15 * k ^ 2 := by
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have k0 := T.k0
  have r0 := T.r0
  have b0 := T.b0
  have kr := T.kr
  have r3 := T.cubes
  have big : 0 < β + 3 * √3 * r := by positivity
  have D : 3 * √3 * r = √3 * k + 4 * √3 * r ^ 3 := by rw [kr]; ring
  have M1 : log (β + √3 * k) ≤ log (β + 3 * √3 * r) := log_le_log (by positivity) (by rw [D]; linarith [(by positivity : 0 ≤ 4 * √3 * r ^ 3)])
  have M2 : log (β + 3 * √3 * r) - log (β + √3 * k) ≤ 0.15 * k ^ 2 := by
    have p : 0 < β + √3 * k := by positivity
    have := log_le_sub_one_of_pos (div_pos big p)
    rw [log_div big.ne' p.ne'] at this
    refine this.trans ?_
    rw [show (β + 3 * √3 * r) / (β + √3 * k) - 1 = 4 * √3 * r ^ 3 / (β + √3 * k) by rw [D]; field_simp; ring, div_le_iff₀ p]
    have e1 : 4 * √3 * r ^ 3 ≤ 4 * √3 * (0.0371 * k ^ 3) := by gcongr
    have e2 : 0.15 * k ^ 2 * (√3 * k) ≤ 0.15 * k ^ 2 * (β + √3 * k) := by gcongr; linarith
    have e3 : 0 < √3 * k ^ 3 := by positivity
    linarith
  exact ⟨M1, M2⟩

/-- The two roots at the horizons, and what both parts that are summed hang on. -/
theorem Turns.roots : |√(2 / (1 + k) + l) - √3| ≤ 1 * (β + k) ∧ |√(2 / (1 - k) + l) - √3| ≤ 1 * (β + k) ∧
    0 < 2 / (1 + k) - m ∧ 2 / (1 + k) - m ≤ 4.1 * (β + k) ∧ 2 / (1 - k) - m ≤ 6.2 * (β + k) ∧ 2 / (1 - k) - 2 / (1 + k) = 4 * k / (1 - k ^ 2) ∧
    1 + a / S - m ≤ 4.1 * (β + k) := by
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨a1, a2⟩ := T.about_a
  obtain ⟨g1, g2⟩ := T.small
  obtain ⟨l1, l2⟩ := abs_le.mp T.about_l
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have ms := T.ms
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have u1 : 2 - 2 * k ≤ 2 / (1 + k) := by rw [le_div_iff₀ h1]; nlinarith [sq_nonneg k]
  have u2 : 2 / (1 + k) ≤ 2 := by rw [div_le_iff₀ h1]; linarith
  have u3 : 2 / (1 - k) ≤ 2 + 2.01 * k := by rw [div_le_iff₀ h2]; nlinarith
  have u4 : 2 ≤ 2 / (1 - k) := by rw [le_div_iff₀ h2]; linarith
  have part : ∀ v : ℝ, |v - 3| ≤ 3.43 * (β + k) → |√v - √3| ≤ 1 * (β + k) := fun v hv => by
    obtain ⟨v1, v2⟩ := abs_le.mp hv
    have v0 : 1.72 ^ 2 ≤ v := by norm_num; linarith
    have e1 : 1.72 ≤ √v := le_sqrt_of_sq_le v0
    have e2 : √v ^ 2 = v := sq_sqrt (by linarith)
    have e3 : √v - √3 = (v - 3) / (√v + √3) := by rw [eq_div_iff (by positivity)]; linear_combination e2 - q2
    rw [e3, abs_div, abs_of_pos (by positivity : 0 < √v + √3), div_le_iff₀ (by positivity)]
    have : 0 ≤ (β + k) * (√v + √3 - 3.43) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨part _ (by rw [abs_le]; constructor <;> linarith), part _ (by rw [abs_le]; constructor <;> linarith), by linarith [T.out], by linarith, by linarith, ?_, ?_⟩
  · have : 0 < 1 - k ^ 2 := by nlinarith
    field_simp
    ring
  · have : a / S ≤ 1 := by rw [div_le_one T.S0]; linarith
    linarith

/-- Where the two horizons are, as a pair. -/
theorem Turns.two_horizons : Twin (21 / 10) (1 / 10) (β + k) r 2 (-6) (2 / (1 + k)) (2 / (1 - k)) := by
  obtain ⟨z1, _, _, _⟩ := T.sizes
  obtain ⟨r1, r2, _, _⟩ := T.angle
  obtain ⟨_, _, _, _, _, pq, _⟩ := T.roots
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have r0 := T.r0
  have kr := T.kr
  clear T
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have v1 : 2 - 2 * k ≤ 2 / (1 + k) := by rw [le_div_iff₀ h1]; linarith [sq_nonneg k]
  have v2 : 2 / (1 + k) < 2 := by rw [div_lt_iff₀ h1]; linarith
  have v3 : 2 / (1 - k) ≤ 2 + 2.01 * k := by rw [div_le_iff₀ h2]; nlinarith
  have v4 : 2 < 2 / (1 - k) := by rw [lt_div_iff₀ h2]; linarith
  have z0 : 0 ≤ β + k := by linarith
  refine ⟨z0, z1, r0.le, by norm_num, by norm_num, by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith, ?_⟩
  have k2 : k ^ 2 ≤ 0.001 * k := by rw [pow_two]; gcongr; linarith
  have h3 : 0.99 ≤ 1 - k ^ 2 := by linarith
  have h4 : 0 < 1 - k ^ 2 := by linarith
  have e : 2 / (1 + k) - 2 / (1 - k) - 2 * -6 * r = (16 * r ^ 3 - 12 * r * k ^ 2) / (1 - k ^ 2) := by
    rw [show 2 / (1 + k) - 2 / (1 - k) - 2 * -6 * r = 12 * r - (2 / (1 - k) - 2 / (1 + k)) by ring, pq, eq_div_iff h4.ne', sub_mul, div_mul_cancel₀ _ h4.ne']
    linear_combination -4 * kr
  have r3 : 16 * r ^ 3 ≤ 0.016 * (r * (β + k)) := by
    have : r ^ 3 = r * r * r := by ring
    rw [this]
    have : r * r * r ≤ r * (β + k) * 0.001 := by gcongr <;> linarith
    linarith
  have rkk : 12 * r * k ^ 2 ≤ 0.012 * (r * (β + k)) := by
    have : r * k ^ 2 ≤ r * (0.001 * (β + k)) := by gcongr; linarith
    linarith
  have p1 : 0 ≤ 16 * r ^ 3 := by positivity
  have p2 : 0 ≤ 12 * r * k ^ 2 := by positivity
  have p3 : 0 ≤ r * (β + k) := by positivity
  rw [e, abs_div, abs_of_pos h4, div_le_iff₀ h4, abs_le]
  have : r * (β + k) * 0.99 ≤ r * (β + k) * (1 - k ^ 2) := by gcongr
  constructor <;> linarith

theorem Turns.poles : Pole (2 / (1 + k) - m) (n - m) ((1 + a / S - 2 / (1 + k)) / (a * √(2 / (1 + k) + l))) ∧
    Pole (2 / (1 - k) - m) (n - m) (-(1 + a / S - 2 / (1 - k)) / (a * √(2 / (1 - k) + l))) := by
  obtain ⟨_, _, p0, _, _, pq, _⟩ := T.roots
  have a0 := T.a0
  have l0 := T.l0
  have k0 := T.k0
  have k1 := T.k1
  have mn := T.mn
  obtain ⟨u1, u2⟩ := T.up
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have h3 : 0 < 1 - k ^ 2 := by nlinarith
  have d : 0 < 4 * k / (1 - k ^ 2) := by positivity
  have part : ∀ u : ℝ, 0 < u → a ^ 2 * u ^ 2 = u - 1 → ((1 + a / S - u) / (a * √(u + l))) ^ 2 = (u - m) * (u - m - (n - m)) := fun u u0 hu => by
    have e2 : √(u + l) ^ 2 = u + l := sq_sqrt (by linarith)
    rw [div_pow, T.horizon hu, mul_pow, e2, div_eq_iff (by positivity)]
    ring
  refine ⟨⟨p0, by linarith, part _ (by positivity) u1⟩, ⟨by linarith, by linarith, ?_⟩⟩
  rw [neg_div, neg_sq]
  exact part _ (by positivity) u2

set_option maxHeartbeats 1000000 in
-- Many short steps in one count.
/-- The part that both horizons pull at, all the way out. -/
theorem Turns.horizons_end {P Q : ℝ} (hP : P = (1 + a / S - 2 / (1 + k)) / (a * √(2 / (1 + k) + l))) (hQ : Q = -(1 + a / S - 2 / (1 - k)) / (a * √(2 / (1 - k) + l))) :
    |a / k * ((log (2 / (1 + k) - m + P) - log (2 / (1 + k) - m - P)) + (log (2 / (1 - k) - m + Q) - log (2 / (1 - k) - m - Q))) -
      (log (1 + √3 * k / β) / (2 * k) + 8 * √3 / 9)| ≤ 330 * (β + k) + k * log (1 / β) := by
  obtain ⟨H, H'⟩ := T.poles
  rw [← hP] at H
  rw [← hQ] at H'
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨a1, a2⟩ := T.about_a
  obtain ⟨r1, r2, c1, c2⟩ := T.angle
  obtain ⟨t1, t2, t3, t4, t5⟩ := T.places
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  obtain ⟨u1, u2⟩ := T.up
  have a0 := T.a0
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have r0 := T.r0
  have kr := T.kr
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have v1 : 2 - 2 * k ≤ 2 / (1 + k) := by rw [le_div_iff₀ h1]; nlinarith [sq_nonneg k]
  have v2 : 2 / (1 + k) < 2 := by rw [div_lt_iff₀ h1]; linarith
  have v3 : 2 / (1 - k) ≤ 2 + 2.01 * k := by rw [div_le_iff₀ h2]; nlinarith
  have v4 : 2 < 2 / (1 - k) := by rw [lt_div_iff₀ h2]; linarith
  have z0 : 0 ≤ β + k := by linarith
  have rk : √3 * r ≤ 1.7321 * r := by gcongr
  have rz : r ≤ 0.3334 * (β + k) := by linarith
  have r2' : r ^ 2 ≤ r * 0.001 := by rw [pow_two]; gcongr; linarith
  -- the two slopes
  have Tt : Twin (3 / 10) 0 (β + k) r (1 / 2) (-(√3 / 2)) (c / 2 - √3 / 2 * r) (c / 2 + √3 / 2 * r) := by
    refine ⟨z0, z1, r0.le, by norm_num, le_rfl, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [show c / 2 - √3 / 2 * r - (c / 2 + √3 / 2 * r) - 2 * -(√3 / 2) * r = 0 by ring]; simp
  have Tu := T.two_horizons
  have ha : |a - 1 / 2| ≤ 1 / 100 * (β + k) := by rw [abs_le]; constructor <;> nlinarith
  have hS : |S - 1 / 2| ≤ 1 * (β + k) := by rw [abs_le]; constructor <;> linarith
  have Λ := slope_pair z0 z1 r0.le ha hS T.about_l Tt Tu
  have g1 := T.grows t3 t5 u1 (by linarith) (Or.inr (by
    have : 0 < 2 * (c / 2 - √3 / 2 * r) ^ 2 := by positivity
    have sq : (c / 2 - √3 / 2 * r) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ t3.le t2 2
    have w1 : 2 ≤ 1 / (2 * (c / 2 - √3 / 2 * r) ^ 2) := by rw [le_div_iff₀ this]; linarith
    have w2 : 3 / (8 * (c / 2 - √3 / 2 * r) ^ 2) = 3 / 4 * (1 / (2 * (c / 2 - √3 / 2 * r) ^ 2)) := by field_simp; norm_num
    rw [w2]
    constructor <;> linarith))
  have g2 := T.grows (by linarith) t4 u2 (by linarith) (Or.inl (by
    have : 0 < 2 * (c / 2 + √3 / 2 * r) ^ 2 := by positivity
    have sq : (1 / 2) ^ 2 ≤ (c / 2 + √3 / 2 * r) ^ 2 := pow_le_pow_left₀ (by norm_num) t1 2
    have w1 : 1 / (2 * (c / 2 + √3 / 2 * r) ^ 2) ≤ 2 := by rw [div_le_iff₀ this]; linarith
    have w2 : 3 / (8 * (c / 2 + √3 / 2 * r) ^ 2) = 3 / 4 * (1 / (2 * (c / 2 + √3 / 2 * r) ^ 2)) := by field_simp; norm_num
    rw [w2]
    constructor <;> linarith))
  have d1 : S - 4 * (c / 2 - √3 / 2 * r) ^ 3 = β + 3 * √3 * r := by linarith [T.bS]
  have d2 : S - 4 * (c / 2 + √3 / 2 * r) ^ 3 = β := by linarith [T.bS]
  rw [d1] at g1
  rw [d2] at g2
  generalize slope a S l (c / 2 - √3 / 2 * r) (2 / (1 + k)) = f at *
  generalize slope a S l (c / 2 + √3 / 2 * r) (2 / (1 - k)) = g at *
  have i3 : 4 / √3 = 4 * √3 / 3 := by rw [div_eq_div_iff q0.ne' (by norm_num)]; linear_combination -4 * q2
  have f0a : 0.357 ≤ 8 / 3 - 4 / √3 := by rw [i3]; linarith
  have f0b : 8 / 3 - 4 / √3 ≤ 0.358 := by rw [i3]; linarith
  obtain ⟨f1, f2⟩ := Λ.above (L := 0.297) (by linarith)
  have f3 : 0 < f := by linarith
  have f4 : 0 < g := by linarith
  have big : 0 < β + 3 * √3 * r := by positivity
  -- each pair of logarithms is one
  have one : ∀ p ρ P : ℝ, Pole p ρ P → log (p + P) - log (p - P) = log (p - ρ / 2 + P) - log (ρ / 2) ∧ 0 < p - ρ / 2 + P := fun p ρ P h => by
    obtain ⟨h1, h2⟩ := abs_lt.mp h.lt
    have a1 : 0 < p + P := by linarith
    have a2 : 0 < p - P := by linarith
    have ρ0 := h.ρ0
    have e : (p - P) * (p - ρ / 2 + P) = (p + P) * (ρ / 2) := by linear_combination -h.sq
    have a3 : 0 < p - ρ / 2 + P := (mul_pos_iff_of_pos_left a2).mp (by rw [e]; positivity)
    refine ⟨?_, a3⟩
    have := congrArg log e
    rw [log_mul a2.ne' a3.ne', log_mul a1.ne' (by positivity)] at this
    linarith
  have two : ∀ p ρ P : ℝ, Pole p ρ P → log (p + P) - log (p - P) = log (ρ / 2) - log (p - ρ / 2 - P) := fun p ρ P h => by
    have h' : Pole p ρ (-P) := ⟨h.p0, h.ρ0, by rw [neg_sq]; exact h.sq⟩
    have := (one _ _ _ h').1
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith
  have j1 : 2 / (1 + k) - m - (n - m) / 2 + P = (β + 3 * √3 * r) * f := by rw [← g1, hP, div_eq_mul_one_div]; ring
  have j2 : 2 / (1 - k) - m - (n - m) / 2 - Q = β * g := by rw [← g2, hQ, neg_div, div_eq_mul_one_div]; ring
  rw [(one _ _ _ H).1, two _ _ _ H', j1, j2, log_mul big.ne' f3.ne', log_mul b0.ne' f4.ne']
  -- the slopes
  obtain ⟨o1, o2⟩ := abs_le.mp Λ.odd
  obtain ⟨n1, n2⟩ := abs_le.mp Λ.one
  obtain ⟨n3, n4⟩ := abs_le.mp Λ.two
  have rz0 : 0 ≤ r * (β + k) := by positivity
  generalize 8 / 3 - 4 / √3 = F at *
  have m1 : log f - log g ≤ 8 * √3 / 3 * (2 * r) + 1810 * (r * (β + k)) := by
    have := log_le_sub_one_of_pos (div_pos f3 f4)
    rw [log_div f3.ne' f4.ne'] at this
    refine this.trans ?_
    rw [show f / g - 1 = (f - g) / g by field_simp, div_le_iff₀ f4]
    have e1 : 8 * √3 / 3 * (2 * r) * (F - g) ≤ 9.24 * r * (12 * (β + k)) := by
      rcases le_total 0 (F - g) with h | h
      · have : 8 * √3 / 3 * (2 * r) ≤ 9.24 * r := by linarith
        have q : F - g ≤ 12 * (β + k) := by linarith
        gcongr
      · have : 8 * √3 / 3 * (2 * r) * (F - g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        have : 0 ≤ 9.24 * r * (12 * (β + k)) := by positivity
        linarith
    have e2 : 1810 * (r * (β + k)) * 0.297 ≤ 1810 * (r * (β + k)) * g := by gcongr
    linarith
  have m2 : 8 * √3 / 3 * (2 * r) - 1810 * (r * (β + k)) ≤ log f - log g := by
    have := log_le_sub_one_of_pos (div_pos f4 f3)
    rw [log_div f4.ne' f3.ne'] at this
    have h : (f - g) / f ≤ log f - log g := by
      have : g / f - 1 = -((f - g) / f) := by field_simp; ring
      linarith
    refine le_trans ?_ h
    rw [le_div_iff₀ f3]
    have e1 : 8 * √3 / 3 * (2 * r) * (f - F) ≤ 9.24 * r * (12 * (β + k)) := by
      rcases le_total 0 (f - F) with h | h
      · have : 8 * √3 / 3 * (2 * r) ≤ 9.24 * r := by linarith
        have q : f - F ≤ 12 * (β + k) := by linarith
        gcongr
      · have : 8 * √3 / 3 * (2 * r) * (f - F) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        have : 0 ≤ 9.24 * r * (12 * (β + k)) := by positivity
        linarith
    have e2 : 1810 * (r * (β + k)) * 0.297 ≤ 1810 * (r * (β + k)) * f := by gcongr
    linarith
  -- the leading term
  have L1 : log (1 + √3 * k / β) = log (β + √3 * k) - log β := by
    rw [← log_div (by positivity) b0.ne']; congr 1; field_simp
  have r3 := T.cubes
  obtain ⟨M1, M2⟩ := T.beside
  have M3 : log (β + 3 * √3 * r) ≤ 0 := log_nonpos big.le (by linarith)
  have M4 : 0 ≤ log (β + 3 * √3 * r) - log β := sub_nonneg.mpr (log_le_log b0 (by linarith [(by positivity : 0 < 3 * √3 * r)]))
  have L0 : log (1 / β) = -log β := by rw [one_div, log_inv]
  rw [L1, L0]
  generalize log (β + 3 * √3 * r) = X at *
  generalize log (β + √3 * k) = X' at *
  generalize log β = B at *
  have B0 : B ≤ 0 := by linarith
  have split : a / k * (X + log f - log ((n - m) / 2) + (log ((n - m) / 2) - (B + log g))) - ((X' - B) / (2 * k) + 8 * √3 / 9) =
      ((X - X') / 2 - (1 / 2 - a) * (X - B) + (a * (log f - log g) - 8 * √3 / 9 * k)) / k := by field_simp; ring
  rw [split]
  generalize log f - log g = E at *
  have rz1 : r * (β + k) ≤ 0.3334 * (k * (β + k)) := by
    have := mul_le_mul_of_nonneg_right r1 z0
    linarith
  have rz2 : r * (β + k) ≤ r * 0.005 := by gcongr; linarith
  have kz : 0 ≤ k * (β + k) := by positivity
  have kk : k ^ 2 ≤ k * (β + k) := by rw [pow_two]; gcongr; linarith
  have qr : 1.732 * r ≤ √3 * r := by gcongr
  have E0 : 0 ≤ E := by linarith
  have E1 : E ≤ 19 * r := by linarith
  have e9 : 8 * √3 / 9 * k = 8 * √3 / 3 * r - 32 * √3 / 9 * r ^ 3 := by rw [kr]; ring
  have k3 : k ^ 3 ≤ 0.001 * (k * (β + k)) := by
    have : k ^ 3 = k * k * k := by ring
    have : k * k * k ≤ k * (β + k) * 0.001 := by gcongr <;> linarith
    linarith
  have r4 : 32 * √3 / 9 * r ^ 3 ≤ 0.001 * (k * (β + k)) := by
    have : 32 * √3 / 9 * r ^ 3 ≤ 6.2 * (0.0371 * k ^ 3) := by
      have : 32 * √3 / 9 ≤ 6.2 := by linarith
      gcongr
    have : 0 < k ^ 3 := by positivity
    linarith
  have r5 : 0 ≤ 32 * √3 / 9 * r ^ 3 := by positivity
  have ha0 : 0 ≤ 1 / 2 - a := by linarith
  have ha1 : 1 / 2 - a ≤ 0.255 * k ^ 2 := by linarith
  have w1 : 0 ≤ (1 / 2 - a) * (X - B) := mul_nonneg ha0 M4
  have w2 : (1 / 2 - a) * (X - B) ≤ 0.255 * k ^ 2 * -B := by gcongr; linarith
  have w3 : (1 / 2 - a) * E ≤ 0.255 * k ^ 2 * (19 * r) := by gcongr
  have w4 : 0 ≤ (1 / 2 - a) * E := mul_nonneg ha0 E0
  have w5 : 0.255 * k ^ 2 * (19 * r) ≤ 0.01 * (k * (β + k)) := by
    have : k ^ 2 * r ≤ k ^ 2 * 0.001 := by gcongr; linarith
    linarith
  have w6 : 0 ≤ k ^ 2 * -B := mul_nonneg (sq_nonneg k) (by linarith)
  rw [abs_div, abs_of_pos k0, div_le_iff₀ k0, abs_le]
  have tot : (330 * (β + k) + k * -B) * k = 330 * (k * (β + k)) + k ^ 2 * -B := by ring
  rw [tot]
  constructor <;> linarith

end

end BlackHole.Between
