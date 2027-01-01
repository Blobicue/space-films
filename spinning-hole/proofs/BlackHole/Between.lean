import BlackHole.Round

/-!
Between the two laws of the rings. Round a hole that turns slower than the fastest, each ring of light is a fixed number of times nearer to the edge of the
dark than the last (`rings_turning`). Round the fastest that is no longer so, and they come nearer far more slowly (`fastest_rings`). Here is one law for both, for
light in the plane of the gas that goes the way the hole turns: with `κ` for how little the hole lacks of the fastest, `√(1 - a²)`, light that passes `β` outside
of the edge has turned, on its way from its nearest to any place outside, by nearly `log (1 + 2 √3 κ / β) / (2 κ)`.

First what is left of the equation close to the horizon of a nearly fastest hole. It can be summed up whole (`near_sum`).
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

theorem two_logs {A E O s q R : ℝ} (hs : s ≠ 0) (h1 : E + O ≠ 0) (h2 : E - O ≠ 0) (key : A * O * s * 2 + R = 2 * q * E) :
    (A + q / s) / (E + O) - (A - q / s) / (E - O) = R / s / (E ^ 2 - O ^ 2) := by
  have hR : R / s = 2 * (q / s) * E - 2 * A * O := by
    rw [div_eq_iff hs]
    have : q / s * s = q := div_mul_cancel₀ q hs
    linear_combination key - 2 * E * this
  rw [hR, div_sub_div _ _ h1 h2]
  congr 1 <;> ring

/-- How far out light turns back, `m`, and how little the hole lacks of the fastest, `k`, both small; and two numbers that go with these. -/
structure Small (m k d e : ℝ) : Prop where
  k_pos : 0 < k
  d_pos : 0 < d
  e_pos : 0 < e
  d_is : d ^ 2 = m ^ 2 - k ^ 2
  e_is : e = 4 * d - 2 * m
  /-- Light passes outside of the edge. -/
  out : 0 < 2 * m - d - √3 * k

/-- By how much light turns there, with `y ^ 2` for how far it is from where it turned back. -/
noncomputable def near (m d e y : ℝ) : ℝ := 2 * (2 * y ^ 2 + d) / ((y ^ 4 + 2 * m * y ^ 2 + d ^ 2) * √(3 * y ^ 2 + e))

noncomputable def even (m d e y : ℝ) : ℝ := d * e + (4 * m - 2 * d) * y ^ 2

noncomputable def odd (k e y : ℝ) : ℝ := 2 * k * (y * √(3 * y ^ 2 + e))

/-- All of that from there on. -/
noncomputable def summed (m k d e y : ℝ) : ℝ := (log (even m d e y + odd k e y) - log (even m d e y - odd k e y)) / (2 * k)

section
variable {m k d e : ℝ} (P : Small m k d e)
include P

theorem Small.m_pos : 0 < m := by
  have := P.out
  have := mul_pos (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) P.k_pos
  linarith [P.d_pos]

theorem Small.d_le : d ≤ m := by
  have := P.d_is
  nlinarith [P.d_pos, P.m_pos, P.k_pos]

theorem Small.squares (y : ℝ) : even m d e y ^ 2 - odd k e y ^ 2 = e ^ 2 * (y ^ 4 + 2 * m * y ^ 2 + d ^ 2) := by
  have s := sq_sqrt (by have := P.e_pos; positivity : 0 ≤ 3 * y ^ 2 + e)
  have h : odd k e y ^ 2 = 4 * k ^ 2 * y ^ 2 * (3 * y ^ 2 + e) := by unfold odd; rw [mul_pow, mul_pow _ (√_), s]; ring
  have k2 : k ^ 2 = m ^ 2 - d ^ 2 := by linarith [P.d_is]
  rw [h, k2, P.e_is]
  unfold even
  ring

theorem Small.under_pos (y : ℝ) : 0 < y ^ 4 + 2 * m * y ^ 2 + d ^ 2 := by
  have := P.d_pos
  have := P.m_pos
  positivity

theorem Small.even_pos (y : ℝ) : 0 < even m d e y := by
  have a := P.d_pos
  have b := P.e_pos
  have c : 0 ≤ 4 * m - 2 * d := by linarith [P.d_le, P.m_pos]
  unfold even
  positivity

theorem Small.odd_lt (y : ℝ) : 0 < even m d e y - odd k e y ∧ 0 < even m d e y + odd k e y := by
  have h : odd k e y ^ 2 < even m d e y ^ 2 := by
    have := P.squares y
    have := mul_pos (pow_pos P.e_pos 2) (P.under_pos y)
    linarith
  have := abs_lt_of_sq_lt_sq' h (P.even_pos y).le
  constructor <;> linarith [this.1, this.2]

theorem Small.summed_deriv (y : ℝ) : HasDerivAt (summed m k d e) (near m d e y) y := by
  have e0 := P.e_pos
  have k0 := P.k_pos
  have r0 : 0 < 3 * y ^ 2 + e := by positivity
  have s0 : 0 < √(3 * y ^ 2 + e) := sqrt_pos.mpr r0
  have s2 := sq_sqrt r0.le
  have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hs : HasDerivAt (fun y : ℝ => √(3 * y ^ 2 + e)) (3 * (2 * y) / (2 * √(3 * y ^ 2 + e))) y := ((sq.const_mul 3).add_const e).sqrt r0.ne'
  have ho : HasDerivAt (odd k e) (2 * k * ((6 * y ^ 2 + e) / √(3 * y ^ 2 + e))) y := by
    refine (((hasDerivAt_id' y).mul hs).const_mul (2 * k)).congr_deriv ?_
    congr 1
    field_simp
    linear_combination s2
  have hv : HasDerivAt (even m d e) ((4 * m - 2 * d) * (2 * y)) y := (sq.const_mul (4 * m - 2 * d)).const_add (d * e)
  obtain ⟨p1, p2⟩ := P.odd_lt y
  have h := (((hv.add ho).log p2.ne').sub ((hv.sub ho).log p1.ne')).div_const (2 * k)
  have key : (4 * m - 2 * d) * (2 * y) * odd k e y * √(3 * y ^ 2 + e) * 2 + 2 * k * (2 * e ^ 2 * (2 * y ^ 2 + d)) =
      2 * (2 * k * (6 * y ^ 2 + e)) * even m d e y := by
    have o : odd k e y * √(3 * y ^ 2 + e) = 2 * k * y * (3 * y ^ 2 + e) := by unfold odd; linear_combination 2 * k * y * s2
    unfold even
    rw [P.e_is] at o ⊢
    linear_combination (4 * m - 2 * d) * (2 * y) * 2 * o
  have two := two_logs s0.ne' p2.ne' p1.ne' key
  rw [P.squares y, mul_div_assoc (2 * k)] at two
  refine h.congr_deriv ((congrArg (· / (2 * k)) two).trans ?_)
  have u := P.under_pos y
  unfold near
  field_simp

theorem Small.near_continuous : Continuous (near m d e) := by
  have e0 := P.e_pos
  have c1 : Continuous fun y : ℝ => 2 * (2 * y ^ 2 + d) := by fun_prop
  have c2 : Continuous fun y : ℝ => (y ^ 4 + 2 * m * y ^ 2 + d ^ 2) * √(3 * y ^ 2 + e) := by fun_prop
  exact c1.div c2 fun y => (mul_pos (P.under_pos y) (sqrt_pos.mpr (by positivity))).ne'

theorem Small.near_nonneg (y : ℝ) : 0 ≤ near m d e y := by
  have := P.under_pos y
  have := P.d_pos
  unfold near
  positivity

/-- What is left of the equation near the horizon, summed up. -/
theorem Small.near_sum (Y : ℝ) : ∫ y in (0 : ℝ)..Y, near m d e y = summed m k d e Y := by
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => P.summed_deriv y) (P.near_continuous.intervalIntegrable _ _)]
  simp [summed, odd]

/-- What it comes to in the end. -/
noncomputable def whole (m k d : ℝ) : ℝ := log (1 + 2 * √3 * k / (2 * m - d - √3 * k)) / (2 * k)

theorem Small.summed_tends : Tendsto (summed m k d e) atTop (𝓝 (whole m k d)) := by
  have b := P.out
  have k0 := P.k_pos
  have s3 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  set f : ℝ → ℝ := fun u => (log (d * e * u + (4 * m - 2 * d) + 2 * k * √(3 + e * u)) - log (d * e * u + (4 * m - 2 * d) - 2 * k * √(3 + e * u))) / (2 * k) with hf
  have p1 : 0 < 4 * m - 2 * d - 2 * k * √3 := by nlinarith
  have p2 : 0 < 4 * m - 2 * d + 2 * k * √3 := by have := mul_pos k0 s3; linarith
  have c : ContinuousAt f 0 := by
    have c1 : ContinuousAt (fun u : ℝ => d * e * u + (4 * m - 2 * d) + 2 * k * √(3 + e * u)) 0 := by fun_prop
    have c2 : ContinuousAt (fun u : ℝ => d * e * u + (4 * m - 2 * d) - 2 * k * √(3 + e * u)) 0 := by fun_prop
    refine ((c1.log ?_).sub (c2.log ?_)).div_const _
    · simp only [mul_zero, zero_add, add_zero]; exact p2.ne'
    · simp only [mul_zero, zero_add, add_zero]; exact p1.ne'
  have v : f 0 = whole m k d := by
    simp only [hf, mul_zero, zero_add, add_zero]
    unfold whole
    rw [← log_div p2.ne' p1.ne']
    have n1 : 4 * m - 2 * d + 2 * k * √3 = 2 * (2 * m - d - √3 * k + 2 * √3 * k) := by ring
    have n2 : 4 * m - 2 * d - 2 * k * √3 = 2 * (2 * m - d - √3 * k) := by ring
    rw [n1, n2, mul_div_mul_left _ _ two_ne_zero, add_div, div_self b.ne']
  have t : Tendsto (fun y : ℝ => (y ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h := c.tendsto.comp t
  rw [v] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have y2 : 0 < y ^ 2 := by positivity
  have r : √(3 * y ^ 2 + e) = y * √(3 + e * (y ^ 2)⁻¹) := by
    rw [show 3 * y ^ 2 + e = y ^ 2 * (3 + e * (y ^ 2)⁻¹) by field_simp, sqrt_mul y2.le, sqrt_sq hy.le]
  obtain ⟨q1, q2⟩ := P.odd_lt y
  have e1 : even m d e y + odd k e y = y ^ 2 * (d * e * (y ^ 2)⁻¹ + (4 * m - 2 * d) + 2 * k * √(3 + e * (y ^ 2)⁻¹)) := by
    unfold even odd
    rw [r]
    field_simp
  have e2 : even m d e y - odd k e y = y ^ 2 * (d * e * (y ^ 2)⁻¹ + (4 * m - 2 * d) - 2 * k * √(3 + e * (y ^ 2)⁻¹)) := by
    unfold even odd
    rw [r]
    field_simp
  have n1 : d * e * (y ^ 2)⁻¹ + (4 * m - 2 * d) + 2 * k * √(3 + e * (y ^ 2)⁻¹) ≠ 0 := by
    intro h0; rw [e1, h0] at q2; simp at q2
  have n2 : d * e * (y ^ 2)⁻¹ + (4 * m - 2 * d) - 2 * k * √(3 + e * (y ^ 2)⁻¹) ≠ 0 := by
    intro h0; rw [e2, h0] at q1; simp at q1
  simp only [Function.comp_apply, hf]
  unfold summed
  rw [e1, e2, log_mul y2.ne' n1, log_mul y2.ne' n2]
  ring

theorem Small.summed_mono : Monotone (summed m k d e) :=
  monotone_of_deriv_nonneg (fun y => (P.summed_deriv y).differentiableAt) fun y => by rw [(P.summed_deriv y).deriv]; exact P.near_nonneg y

theorem Small.summed_le (Y : ℝ) : summed m k d e Y ≤ whole m k d := P.summed_mono.ge_of_tendsto P.summed_tends Y

/-- What is missing of it from some way out on is no more than that place says, however small `m` and `k` are. -/
theorem Small.whole_le {Y : ℝ} (hY : 0 < Y) : whole m k d ≤ summed m k d e Y + 2 / Y ^ 2 := by
  have d0 := P.d_pos
  have m0 := P.m_pos
  have e0 := P.e_pos
  have less : ∀ y, 0 < y → near m d e y ≤ 4 / y ^ 3 := fun y hy => by
    have s : y ≤ √(3 * y ^ 2 + e) := le_sqrt_of_sq_le (by nlinarith)
    have u := P.under_pos y
    unfold near
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 2 * (2 * y ^ 2 + d) * y ^ 2 ≤ 4 * (y ^ 4 + 2 * m * y ^ 2 + d ^ 2) := by
      have := mul_le_mul_of_nonneg_right P.d_le (sq_nonneg y)
      have : 0 ≤ m * y ^ 2 := by positivity
      nlinarith [sq_nonneg d]
    calc 2 * (2 * y ^ 2 + d) * y ^ 3 = 2 * (2 * y ^ 2 + d) * y ^ 2 * y := by ring
      _ ≤ 4 * (y ^ 4 + 2 * m * y ^ 2 + d ^ 2) * √(3 * y ^ 2 + e) := by gcongr
      _ = _ := by ring
  have hd : ∀ y, 0 < y → HasDerivAt (fun y => summed m k d e y + 2 / y ^ 2) (near m d e y - 4 / y ^ 3) y := fun y hy => by
    have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine ((P.summed_deriv y).add ((hasDerivAt_const y (2 : ℝ)).div sq (by positivity))).congr_deriv ?_
    field_simp
    ring
  have anti : AntitoneOn (fun y => summed m k d e y + 2 / y ^ 2) (Ici Y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici Y) (fun y hy => (hd y (hY.trans_le hy)).continuousAt.continuousWithinAt) ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (hY.trans hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y (hY.trans hy)).deriv]
      linarith [less y (hY.trans hy)]
  have t : Tendsto (fun y => summed m k d e y + 2 / y ^ 2) atTop (𝓝 (whole m k d + 0)) := by
    refine P.summed_tends.add ?_
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul 2
    simpa [div_eq_mul_inv, Function.comp_def] using this
  rw [add_zero] at t
  refine le_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop Y] with y hy
  exact anti (mem_Ici.mpr le_rfl) hy hy

end

/-! Two numbers are within a factor `c` of each other. -/

structure Within (c f g : ℝ) : Prop where
  g_pos : 0 < g
  low : g ≤ c * f
  up : f ≤ c * g

section
variable {c c' f g f' g' : ℝ}

theorem Within.c_pos_f_pos (hc : 1 ≤ c) (h : Within c f g) : 0 < f := by
  by_contra n
  have := h.low
  have := h.g_pos
  nlinarith [not_lt.mp n]

theorem Within.mul (hc : 1 ≤ c) (hc' : 1 ≤ c') (h : Within c f g) (h' : Within c' f' g') : Within (c * c') (f * f') (g * g') := by
  have f0 := h.c_pos_f_pos hc
  have f0' := h'.c_pos_f_pos hc'
  refine ⟨mul_pos h.g_pos h'.g_pos, ?_, ?_⟩
  · calc g * g' ≤ (c * f) * (c' * f') := mul_le_mul h.low h'.low h'.g_pos.le (by positivity)
      _ = _ := by ring
  · have := h.g_pos
    calc f * f' ≤ (c * g) * (c' * g') := mul_le_mul h.up h'.up f0'.le (by positivity)
      _ = _ := by ring

theorem Within.inv (hc : 1 ≤ c) (h : Within c f g) : Within c f⁻¹ g⁻¹ := by
  have f0 := h.c_pos_f_pos hc
  have g0 := h.g_pos
  refine ⟨inv_pos.mpr g0, ?_, ?_⟩
  · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ g0 f0]; linarith [h.up]
  · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ f0 g0]; linarith [h.low]

theorem Within.div (hc : 1 ≤ c) (hc' : 1 ≤ c') (h : Within c f g) (h' : Within c' f' g') : Within (c * c') (f / f') (g / g') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul hc hc' (h'.inv hc')

theorem Within.sqrt (hc : 1 ≤ c) (h : Within c f g) : Within c √f √g := by
  have c0 : 0 ≤ c := by linarith
  have r : √c ≤ c := sqrt_le_iff.mpr ⟨c0, by nlinarith⟩
  refine ⟨sqrt_pos.mpr h.g_pos, ?_, ?_⟩
  · calc √g ≤ √(c * f) := sqrt_le_sqrt h.low
      _ = √c * √f := sqrt_mul c0 f
      _ ≤ _ := by gcongr
  · calc √f ≤ √(c * g) := sqrt_le_sqrt h.up
      _ = √c * √g := sqrt_mul c0 g
      _ ≤ _ := by gcongr

theorem Within.add (h : Within c f g) (h' : Within c f' g') : Within c (f + f') (g + g') :=
  ⟨add_pos h.g_pos h'.g_pos, by linarith [h.low, h'.low], by linarith [h.up, h'.up]⟩

theorem Within.mono (hc : 1 ≤ c) (hcc : c ≤ c') (h : Within c f g) : Within c' f g := by
  have f0 := h.c_pos_f_pos hc
  have g0 := h.g_pos
  exact ⟨g0, h.low.trans (by gcongr), h.up.trans (by gcongr)⟩

theorem Within.log (hc : 1 ≤ c) (h : Within c f g) : Within c (log (1 + f)) (log (1 + g)) := by
  have f0 := h.c_pos_f_pos hc
  have g0 := h.g_pos
  have key : ∀ x, 0 < x → Real.log (1 + c * x) ≤ c * Real.log (1 + x) := fun x hx => by
    rw [← log_rpow (by linarith)]
    exact log_le_log (by positivity) (one_add_mul_self_le_rpow_one_add (by linarith) hc)
  exact ⟨log_pos (by linarith), (log_le_log (by linarith) (by linarith [h.low])).trans (key f f0),
    (log_le_log (by linarith) (by linarith [h.up])).trans (key g g0)⟩

/-- Two numbers whose difference is small beside the second are within a factor that is near 1. -/
theorem Within.of_near {η : ℝ} (g0 : 0 < g) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) (h : |f - g| ≤ η * g) : Within (1 + 2 * η) f g := by
  obtain ⟨a, b⟩ := abs_le.mp h
  refine ⟨g0, ?_, by nlinarith⟩
  have : (1 - η) * g ≤ f := by linarith
  have : (1 + 2 * η) * ((1 - η) * g) ≤ (1 + 2 * η) * f := by gcongr
  have : g ≤ (1 + 2 * η) * ((1 - η) * g) := by
    have : 0 ≤ η * (1 - 2 * η) * g := by have : 0 ≤ 1 - 2 * η := by linarith
                                         positivity
    linarith [show (1 + 2 * η) * ((1 - η) * g) = g + η * (1 - 2 * η) * g by ring]
  linarith

end

end BlackHole.Between
