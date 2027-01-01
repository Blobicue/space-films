import BlackHole.Any

/-!
The rings of a hole that turns, for light that stays in the plane of its gas. A way of light there, by 1 over how far out it is, goes by
`(du/dangle)² = depth / goes_round²` (Bardeen, 1973), with `a` for how fast the hole turns, from 0 to 1/2, and `b` for how far aside the light passes, both in
radii of a hole that does not turn. `a < 0` stands for light that goes round against the hole.

All is told by where light goes round, at `2 / p²` radii: `p` is 1 for light that goes against the fastest hole, `2 / √3` for a hole that does not turn, and
2 for light that goes with the fastest. For each angle `θ` more that light turns by, it passes `e ^ (-θ √3 (4 - p²) / (4 p))` times as far from the edge
of the dark (`turning_rings`). Without turning that is `e ^ -θ`. Against the hole it is more, up to `e ^ (-1.3 θ)`. With it, it is less, and at the fastest
nothing is left of it: there the rings do not thin out like that at all.

As in `Any.lean`, that the rings close in on the edge is taken for granted here, and proved in `EveryTurning.lean`.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

-- These four first, and as in `Challenge.lean`: Lean names hidden parts of a definition by where it stands.
/-- How fast light still comes nearer, squared, at `u`, for light that passes at `b`. -/
def depth (a b u : ℝ) : ℝ := 1 + (a ^ 2 - b ^ 2) * u ^ 2 + (b - a) ^ 2 * u ^ 3

/-- How fast it goes round there. -/
noncomputable def goes_round (a b u : ℝ) : ℝ := (b - (b - a) * u) / (1 - u + a ^ 2 * u ^ 2)

/-- How far aside light passes that turns back at `m`. -/
noncomputable def passing (a m : ℝ) : ℝ := a + 1 / (m * (a * m + √(1 - m + a ^ 2 * m ^ 2)))

/-- The angle that light turns by from where it turns back, at `m`, to `us`, with `u` as `m - y²`. -/
noncomputable def round_leg (a us m : ℝ) : ℝ := ∫ y in (0 : ℝ)..√(m - us), 2 * y * goes_round a (passing a m) (m - y ^ 2) / √(depth a (passing a m) (m - y ^ 2))

/-- What a place has of its own in the angle, with the weight of the hole as 1 and `x` for one over how far out it is: `0` for far away. It is for `Next.lean`, and stands
here as `Challenge.lean` has all definitions in one place: only then are they the same to the last hidden part. -/
noncomputable def Between.place (x : ℝ) : ℝ :=
  8 * √3 / 9 + 4 * √3 / 9 * (log (72 * (1 - x)) / 2 - 1 / 2 - log (√3 + √(1 + 2 * x)) + √3 / (√3 + √(1 + 2 * x))) - 2 * √3 / (3 * (1 - x))

/-- What is under the root, `U`, and what is above it, `g`, on the way from where light turns back, `z` before the top, to `w` further out. -/
structure Close (U g : ℝ → ℝ → ℝ) (T κ g₀ C l z₁ : ℝ) : Prop where
  z_pos : 0 < z₁
  l_pos : 0 < l
  l_le : l ≤ κ
  C_nonneg : 0 ≤ C
  T_pos : 0 < T
  near : ∀ z w, 0 < z → z ≤ z₁ → 0 < w → z + w ≤ T →
    |U z w - κ * (2 * z + w)| ≤ C * (2 * z + w) ^ 2 ∧ l * (2 * z + w) ≤ U z w ∧ |g z w - g₀| ≤ C * (2 * z + w)
  under_along : ∀ z, Continuous (U z)
  over_along : ∀ z, Measurable (g z)
  under_top : ∀ w, 0 < w → w < T → 0 < U 0 w ∧ ContinuousAt (fun z => U z w) 0 ∧ ContinuousAt (fun z => g z w) 0

/-- One half of a way, as a sum with nothing endless in it. -/
noncomputable def half (U g : ℝ → ℝ → ℝ) (z Y : ℝ) : ℝ := ∫ y in (0 : ℝ)..Y, 2 * g z (y ^ 2) / √(U z (y ^ 2))

section
variable {U g : ℝ → ℝ → ℝ} {T κ g₀ C l z₁ : ℝ} (P : Close U g T κ g₀ C l z₁)
include P

theorem Close.kappa : 0 < κ := P.l_pos.trans_le P.l_le

theorem Close.never_far : ∃ K, 0 ≤ K ∧ ∀ z y, 0 < z → z ≤ z₁ → 0 < y → z + y ^ 2 ≤ T →
    |2 * g z (y ^ 2) / √(U z (y ^ 2)) - g₀ * (2 / √(κ * (2 * z + y ^ 2)))| ≤ K := by
  have l0 := P.l_pos
  have C0 := P.C_nonneg
  have T0 := P.T_pos
  refine ⟨2 * C * √(l * (2 * T)) / l + |g₀| * (C * √(l * (2 * T)) / l ^ 2), by positivity, fun z y hz hz1 hy hzy => ?_⟩
  have w0 : 0 < y ^ 2 := by positivity
  obtain ⟨n1, n2, n3⟩ := P.near z _ hz hz1 w0 hzy
  have G0 : 0 < 2 * z + y ^ 2 := by linarith
  generalize hG : 2 * z + y ^ 2 = G at *
  obtain ⟨s, hs⟩ : ∃ s, s = √(l * G) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr (by positivity)
  have s2 : s ^ 2 = l * G := by rw [hs]; exact sq_sqrt (by positivity)
  have sm : s ≤ √(l * (2 * T)) := by
    rw [hs]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) l0.le)
  have Gs : G = s ^ 2 / l := by rw [s2]; field_simp
  have big : s ^ 2 ≤ κ * G := by rw [s2]; exact mul_le_mul_of_nonneg_right P.l_le G0.le
  have r := roots_near (a := U z (y ^ 2)) (b := κ * G) s0 (by rw [s2]; exact n2) big
  have r1 : |2 / √(U z (y ^ 2)) - 2 / √(κ * G)| ≤ C * √(l * (2 * T)) / l ^ 2 := by
    refine r.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine n1.trans ?_
    have : C * s / l ^ 2 * s ^ 3 ≤ C * √(l * (2 * T)) / l ^ 2 * s ^ 3 := by gcongr
    refine le_trans (le_of_eq ?_) this
    rw [Gs]
    field_simp
  have su : s ≤ √(U z (y ^ 2)) := le_sqrt_of_sq_le (by rw [s2]; exact n2)
  have r2 : |2 / √(U z (y ^ 2))| ≤ 2 / s := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left two_pos.le s0 su
  have r3 : |g z (y ^ 2) - g₀| * |2 / √(U z (y ^ 2))| ≤ 2 * C * √(l * (2 * T)) / l := by
    refine (mul_le_mul n3 r2 (abs_nonneg _) (by positivity)).trans ?_
    have : 2 * C * s / l ≤ 2 * C * √(l * (2 * T)) / l := by gcongr
    refine le_trans (le_of_eq ?_) this
    rw [Gs]
    field_simp
  have e : 2 * g z (y ^ 2) / √(U z (y ^ 2)) - g₀ * (2 / √(κ * G)) =
      (g z (y ^ 2) - g₀) * (2 / √(U z (y ^ 2))) + g₀ * (2 / √(U z (y ^ 2)) - 2 / √(κ * G)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact r3
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left r1 (abs_nonneg _)

theorem Close.measurable (z : ℝ) : Measurable fun y : ℝ => 2 * g z (y ^ 2) / √(U z (y ^ 2)) := by
  have u := P.under_along z
  have o := P.over_along z
  exact ((o.comp (by fun_prop : Measurable fun y : ℝ => y ^ 2)).const_mul 2).div (by fun_prop : Continuous fun y : ℝ => √(U z (y ^ 2))).measurable

theorem Close.plain_continuous {z : ℝ} (hz : 0 < z) : Continuous fun y : ℝ => g₀ * (2 / √(κ * (2 * z + y ^ 2))) :=
  continuous_const.mul (continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (mul_pos P.kappa (by positivity))).ne')

theorem Close.gap {Y : ℝ} (hY : 0 ≤ Y) (hY1 : Y ^ 2 < T) :
    Tendsto (fun z => ∫ y in (0 : ℝ)..Y, (2 * g z (y ^ 2) / √(U z (y ^ 2)) - g₀ * (2 / √(κ * (2 * z + y ^ 2))))) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..Y, (2 * g 0 (y ^ 2) / √(U 0 (y ^ 2)) - g₀ * (2 / √(κ * (2 * 0 + y ^ 2)))))) := by
  obtain ⟨K, _, far⟩ := P.never_far
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ z₁ ∧ z + Y ^ 2 ≤ T := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min z₁ (T - Y ^ 2) := nhdsWithin_le_nhds (Iio_mem_nhds (lt_min P.z_pos (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, by linarith [b.2]⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_ (by simp) ?_
  · filter_upwards [near] with z h
    exact ((P.measurable z).sub (P.plain_continuous h.1).measurable).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    exact far z y h.1 h.2.1 hy.1 (by linarith [h.2.2])
  · refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have h1 : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    have h2 : 0 < y ^ 2 := by have := hy.1; positivity
    obtain ⟨u0, u1, u2⟩ := P.under_top _ h2 (by linarith)
    have c1 : ContinuousAt (fun z : ℝ => 2 * g z (y ^ 2) / √(U z (y ^ 2))) 0 :=
      (continuousAt_const.mul u2).div u1.sqrt (sqrt_pos.mpr u0).ne'
    have c2 : ContinuousAt (fun z : ℝ => g₀ * (2 / √(κ * (2 * z + y ^ 2)))) 0 := by
      refine continuousAt_const.mul (continuousAt_const.div (by fun_prop) ?_)
      rw [mul_zero, zero_add]
      exact (sqrt_pos.mpr (mul_pos P.kappa h2)).ne'
    exact (c1.sub c2).tendsto.mono_left nhdsWithin_le_nhds

/-- The angle of one half of the way grows with the logarithm of how near to the top the light turns back. -/
theorem Close.leg {X : ℝ} (hX : 0 < X) (hX1 : X < T) :
    ∃ A, Tendsto (fun z => half U g z √(X - z) + g₀ / √κ * log z) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨K, K0, far⟩ := P.never_far
  have k0 := P.kappa
  set Y := √X with hY
  have Y0 : 0 < Y := sqrt_pos.mpr hX
  have Y2 : Y ^ 2 = X := sq_sqrt hX.le
  have hc := P.gap Y0.le (by linarith)
  generalize (∫ y in (0 : ℝ)..Y, (2 * g 0 (y ^ 2) / √(U 0 (y ^ 2)) - g₀ * (2 / √(κ * (2 * 0 + y ^ 2))))) = A at hc
  have toY : Tendsto (fun z : ℝ => √(X - z)) (𝓝[>] 0) (𝓝 Y) := by
    have : ContinuousAt (fun z : ℝ => √(X - z)) 0 := by fun_prop
    simpa [hY] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ z₁ ∧ z ≤ T - X := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min z₁ (T - X) := nhdsWithin_le_nhds (Iio_mem_nhds (lt_min P.z_pos (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, b.2.le⟩
  have ints : ∀ z, 0 < z → z ≤ z₁ → z ≤ T - X → ∀ x, 0 ≤ x → x ≤ Y →
      IntervalIntegrable (fun y => 2 * g z (y ^ 2) / √(U z (y ^ 2))) volume 0 x := by
    intro z h h1 h2 x x0 xY
    have p := (P.plain_continuous h).intervalIntegrable (μ := volume) 0 x
    have d : IntervalIntegrable (fun y => 2 * g z (y ^ 2) / √(U z (y ^ 2)) - g₀ * (2 / √(κ * (2 * z + y ^ 2)))) volume 0 x := by
      refine (intervalIntegrable_const (c := K)).mono_fun' ((P.measurable z).sub (P.plain_continuous h).measurable).aestronglyMeasurable ?_
      rw [uIoc_of_le x0]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
      have : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le (hy.2.trans xY) 2
      exact far z y h h1 hy.1 (by linarith)
    simpa using d.add p
  have fixed : Tendsto (fun z => half U g z Y + g₀ / √κ * log z) (𝓝[>] 0) (𝓝 (A + g₀ / √κ * (2 * log (2 * Y) - log 2))) := by
    have t : Tendsto (fun z : ℝ => g₀ / √κ * (2 * log (Y + √(2 * z + Y ^ 2)) - log 2)) (𝓝[>] 0)
        (𝓝 (g₀ / √κ * (2 * log (2 * Y) - log 2))) := by
      have : ContinuousAt (fun z : ℝ => g₀ / √κ * (2 * log (Y + √(2 * z + Y ^ 2)) - log 2)) 0 := by
        have h : Y + √(2 * 0 + Y ^ 2) ≠ 0 := by positivity
        fun_prop (disch := assumption)
      have e : g₀ / √κ * (2 * log (Y + √(2 * 0 + Y ^ 2)) - log 2) = g₀ / √κ * (2 * log (2 * Y) - log 2) := by
        rw [mul_zero, zero_add, sqrt_sq Y0.le, two_mul Y]
      rw [← e]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine (hc.add t).congr' ?_
    filter_upwards [near] with z h
    rw [integral_sub (ints z h.1 h.2.1 h.2.2 Y Y0.le le_rfl) ((P.plain_continuous h.1).intervalIntegrable _ _)]
    have e : ∫ y in (0 : ℝ)..Y, g₀ * (2 / √(κ * (2 * z + y ^ 2))) = g₀ / √κ * (2 * log (Y + √(2 * z + Y ^ 2)) - (log 2 + log z)) := by
      have f : ∀ y : ℝ, g₀ * (2 / √(κ * (2 * z + y ^ 2))) = g₀ / √κ * (2 / √(2 * z + y ^ 2)) := fun y => by
        rw [sqrt_mul k0.le]
        have := sqrt_pos.mpr k0
        rw [div_mul_div_comm, mul_div_assoc]
      simp only [f]
      rw [intervalIntegral.integral_const_mul, plain_sum h.1, log_mul two_ne_zero h.1.ne']
    rw [e]
    unfold half
    ring
  have rest : Tendsto (fun z => half U g z √(X - z) - half U g z Y) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun z : ℝ => (K + |g₀| * (2 / √(κ * (Y / 2) ^ 2))) * |√(X - z) - Y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((toY.sub_const Y).abs).const_mul (K + |g₀| * (2 / √(κ * (Y / 2) ^ 2)))
    refine squeeze_zero_norm' ?_ b
    filter_upwards [near, toY.eventually (lt_mem_nhds (by linarith : Y / 2 < Y))] with z h hh
    have le : √(X - z) ≤ Y := sqrt_le_sqrt (by linarith [h.1])
    have e : half U g z √(X - z) - half U g z Y = ∫ y in Y..√(X - z), 2 * g z (y ^ 2) / √(U z (y ^ 2)) :=
      integral_interval_sub_left (ints z h.1 h.2.1 h.2.2 _ (sqrt_nonneg _) le) (ints z h.1 h.2.1 h.2.2 _ Y0.le le_rfl)
    rw [e]
    refine norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_comm, uIoc_of_le le] at hy
    have y0 : 0 < y := by linarith [hy.1]
    have y2 : y ^ 2 ≤ X := by rw [← Y2]; exact pow_le_pow_left₀ y0.le hy.2 2
    have a := far z y h.1 h.2.1 y0 (by linarith [h.2.2])
    have p : 0 < κ * (Y / 2) ^ 2 := by positivity
    have more : κ * (Y / 2) ^ 2 ≤ κ * (2 * z + y ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ k0.le
      have := pow_le_pow_left₀ (by positivity) (by linarith [hy.1] : Y / 2 ≤ y) 2
      linarith [h.1]
    have d : |g₀ * (2 / √(κ * (2 * z + y ^ 2)))| ≤ |g₀| * (2 / √(κ * (Y / 2) ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √(κ * (2 * z + y ^ 2)))]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left two_pos.le (sqrt_pos.mpr p) (sqrt_le_sqrt more)) (abs_nonneg _)
    rw [norm_eq_abs]
    have := abs_add_le (2 * g z (y ^ 2) / √(U z (y ^ 2)) - g₀ * (2 / √(κ * (2 * z + y ^ 2)))) (g₀ * (2 / √(κ * (2 * z + y ^ 2))))
    rw [sub_add_cancel] at this
    linarith
  refine ⟨_, (fixed.add rest).congr fun z => ?_⟩
  ring

end

/-- How fast a hole turns round which light goes at `2 / p²` radii. -/
noncomputable def turning (p : ℝ) : ℝ := (3 * p ^ 2 - 4) / (2 * p ^ 3)

/-- From 1 to 2 these are all the holes there are, light going with them and against them. -/
theorem turning_all {p : ℝ} (h1 : 1 < p) (h2 : p < 2) : |turning p| < 1 / 2 := by
  have p0 : 0 < p := by linarith
  have a : 0 < (p - 2) ^ 2 * (p + 1) := mul_pos (by have : p - 2 ≠ 0 := by linarith
                                                    positivity) (by linarith)
  have b : 0 < (p - 1) * (p + 2) ^ 2 := mul_pos (by linarith) (by positivity)
  unfold turning
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [show (p - 1) * (p + 2) ^ 2 = p ^ 3 + 3 * p ^ 2 - 4 by ring]
  · rw [div_lt_iff₀ (by positivity)]; linarith [show (p - 2) ^ 2 * (p + 1) = p ^ 3 - 3 * p ^ 2 + 4 by ring]

/-- Light that passes as `passing` says does turn back there. -/
theorem passing_turns {a m : ℝ} (hm : 0 < m) (hd : 0 ≤ 1 - m + a ^ 2 * m ^ 2) (hr : 0 < a * m + √(1 - m + a ^ 2 * m ^ 2)) :
    (passing a m - a) ^ 2 * m ^ 2 * (1 - m) + 2 * a * (passing a m - a) * m ^ 2 = 1 := by
  unfold passing
  have s := sq_sqrt hd
  generalize √(1 - m + a ^ 2 * m ^ 2) = r at *
  rw [add_sub_cancel_left]
  have h : ∀ A : ℝ, A ≠ 0 → 1 / (m * A) * m * A = 1 := fun A hA => by field_simp
  replace h := h _ hr.ne'
  generalize 1 / (m * (a * m + r)) = x at *
  linear_combination (x * m * r + 1 - a * (x * m) * m) * h - (x * m) ^ 2 * s

/-- How steeply the way back there changes with how far aside light passes. -/
noncomputable def steep (p z : ℝ) : ℝ :=
  (passing (turning p) (p ^ 2 / 2 - z) - turning p + 4 / p ^ 3) * (p ^ 2 / 2 - z) ^ 2 * (1 - (p ^ 2 / 2 - z)) + 2 * turning p * (p ^ 2 / 2 - z) ^ 2

section
variable {p : ℝ} (h1 : 1 < p) (h2 : p < 2)
include h1 h2

theorem at_top : 1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2 = ((4 - p ^ 2) / (4 * p)) ^ 2 ∧
    √(1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2) = (4 - p ^ 2) / (4 * p) ∧
    turning p * (p ^ 2 / 2) + √(1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2) = p / 2 ∧ passing (turning p) (p ^ 2 / 2) = turning p + 4 / p ^ 3 := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  have a : 1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2 = ((4 - p ^ 2) / (4 * p)) ^ 2 := by
    unfold turning
    field_simp
    ring
  have b : √(1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2) = (4 - p ^ 2) / (4 * p) := by
    rw [a]
    exact sqrt_sq (by positivity)
  have c : turning p * (p ^ 2 / 2) + √(1 - p ^ 2 / 2 + turning p ^ 2 * (p ^ 2 / 2) ^ 2) = p / 2 := by
    rw [b]
    unfold turning
    field_simp
    ring
  refine ⟨a, b, c, ?_⟩
  unfold passing
  rw [c]
  field_simp
  norm_num

theorem passing_continuous : ContinuousAt (fun z : ℝ => passing (turning p) (p ^ 2 / 2 - z)) 0 := by
  have p0 : 0 < p := by linarith
  obtain ⟨_, _, t3, _⟩ := at_top h1 h2
  have cr : ContinuousAt (fun z : ℝ => (p ^ 2 / 2 - z) * (turning p * (p ^ 2 / 2 - z) + √(1 - (p ^ 2 / 2 - z) + turning p ^ 2 * (p ^ 2 / 2 - z) ^ 2))) 0 := by
    fun_prop
  have n : (p ^ 2 / 2 - 0) * (turning p * (p ^ 2 / 2 - 0) + √(1 - (p ^ 2 / 2 - 0) + turning p ^ 2 * (p ^ 2 / 2 - 0) ^ 2)) ≠ 0 := by
    simp only [sub_zero]
    rw [t3]
    positivity
  unfold passing
  exact continuousAt_const.add (continuousAt_const.div cr n)

theorem steep_continuous : ContinuousAt (steep p) 0 ∧ steep p 0 = p * (4 - p ^ 2) / 4 := by
  have p0 : 0 < p := by linarith
  obtain ⟨_, _, _, t4⟩ := at_top h1 h2
  have cp := passing_continuous h1 h2
  constructor
  · unfold steep
    fun_prop
  · unfold steep
    simp only [sub_zero]
    rw [t4]
    unfold turning
    field_simp
    ring

/-- Beside the top light passes a little further out, by the square of how far beside. -/
theorem beside_top : ∃ M z₁, 0 < M ∧ 0 < z₁ ∧ z₁ ≤ p ^ 2 / 4 ∧ ∀ z, 0 ≤ z → z ≤ z₁ →
    ((passing (turning p) (p ^ 2 / 2 - z) - turning p) ^ 2 * (p ^ 2 / 2 - z) ^ 2 * (1 - (p ^ 2 / 2 - z)) +
      2 * turning p * (passing (turning p) (p ^ 2 / 2 - z) - turning p) * (p ^ 2 / 2 - z) ^ 2 = 1) ∧
    (passing (turning p) (p ^ 2 / 2 - z) - passing (turning p) (p ^ 2 / 2)) * steep p z = z ^ 2 * (16 / p ^ 6 * (p ^ 2 / 2 - z + p ^ 2 / 4)) ∧
    0 ≤ passing (turning p) (p ^ 2 / 2 - z) - passing (turning p) (p ^ 2 / 2) ∧
    passing (turning p) (p ^ 2 / 2 - z) - passing (turning p) (p ^ 2 / 2) ≤ M * z ^ 2 := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  obtain ⟨t1, _, t3, t4⟩ := at_top h1 h2
  obtain ⟨cH, H0⟩ := steep_continuous h1 h2
  have cd : ContinuousAt (fun z : ℝ => 1 - (p ^ 2 / 2 - z) + turning p ^ 2 * (p ^ 2 / 2 - z) ^ 2) 0 := by fun_prop
  have cr : ContinuousAt (fun z : ℝ => turning p * (p ^ 2 / 2 - z) + √(1 - (p ^ 2 / 2 - z) + turning p ^ 2 * (p ^ 2 / 2 - z) ^ 2)) 0 := by fun_prop
  have Hp : 0 < p * (4 - p ^ 2) / 4 := by positivity
  have e1 := cd.eventually (lt_mem_nhds (a := 0) (by simp only [sub_zero]; rw [t1]; positivity))
  have e2 := cr.eventually (lt_mem_nhds (a := 0) (by simp only [sub_zero]; rw [t3]; positivity))
  have e3 := cH.eventually (lt_mem_nhds (a := p * (4 - p ^ 2) / 8) (by rw [H0]; linarith))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp ((e1.and e2).and e3)
  refine ⟨16 / p ^ 6 * (3 * p ^ 2 / 4) / (p * (4 - p ^ 2) / 8), min (ε / 2) (p ^ 2 / 4), by positivity, by positivity, min_le_right _ _, fun z hz hz1 => ?_⟩
  have z4 : z ≤ p ^ 2 / 4 := hz1.trans (min_le_right _ _)
  have zε : dist z 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz]
    linarith [hz1.trans (min_le_left _ _)]
  obtain ⟨⟨a1, a2⟩, a3⟩ := hε zε
  have p2 : 0 < p ^ 2 := by positivity
  have eq := passing_turns (by linarith : 0 < p ^ 2 / 2 - z) a1.le a2
  refine ⟨eq, ?_⟩
  unfold steep at *
  generalize hb : passing (turning p) (p ^ 2 / 2 - z) = b at *
  rw [t4]
  have at_c : (4 / p ^ 3) * (4 / p ^ 3 + 2 * turning p) = 3 / 2 * (p ^ 2 / 2) * (16 / p ^ 6) := by
    unfold turning
    field_simp
    ring
  have at_1 : (4 / p ^ 3) ^ 2 * (p ^ 2 / 2) ^ 2 * (1 - p ^ 2 / 2) + 2 * turning p * (4 / p ^ 3) * (p ^ 2 / 2) ^ 2 = 1 := by
    unfold turning
    field_simp
    ring
  have sq : (4 / p ^ 3) ^ 2 = 16 / p ^ 6 := by field_simp; norm_num
  have i : (b - (turning p + 4 / p ^ 3)) * ((b - turning p + 4 / p ^ 3) * (p ^ 2 / 2 - z) ^ 2 * (1 - (p ^ 2 / 2 - z)) +
      2 * turning p * (p ^ 2 / 2 - z) ^ 2) = z ^ 2 * (16 / p ^ 6 * (p ^ 2 / 2 - z + p ^ 2 / 4)) := by
    linear_combination eq - at_1 - ((p ^ 2 / 2 - z) ^ 2 - (p ^ 2 / 2) ^ 2) * at_c + ((p ^ 2 / 2 - z) ^ 3 - (p ^ 2 / 2) ^ 3) * sq
  have r0 : 0 ≤ z ^ 2 * (16 / p ^ 6 * (p ^ 2 / 2 - z + p ^ 2 / 4)) := by
    have : 0 ≤ p ^ 2 / 2 - z + p ^ 2 / 4 := by linarith
    positivity
  have h0 : 0 < p * (4 - p ^ 2) / 8 := by positivity
  have pos : 0 ≤ b - (turning p + 4 / p ^ 3) := by
    rw [← i] at r0
    exact nonneg_of_mul_nonneg_left r0 (h0.trans a3)
  refine ⟨i, pos, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  refine (mul_le_mul_of_nonneg_left a3.le pos).trans (i.le.trans ?_)
  have : z ^ 2 * (16 / p ^ 6 * (p ^ 2 / 2 - z + p ^ 2 / 4)) ≤ z ^ 2 * (16 / p ^ 6 * (3 * p ^ 2 / 4)) := by gcongr; linarith
  linarith

end

/-- What is under the root, for a hole that turns. -/
noncomputable def under_turning (p z w : ℝ) : ℝ :=
  (passing (turning p) (p ^ 2 / 2 - z) - turning p) *
    ((passing (turning p) (p ^ 2 / 2 - z) - turning p + 2 * turning p) * (2 * (p ^ 2 / 2 - z) - w) -
      (passing (turning p) (p ^ 2 / 2 - z) - turning p) * (3 * (p ^ 2 / 2 - z) ^ 2 - 3 * (p ^ 2 / 2 - z) * w + w ^ 2))

/-- What is above it. -/
noncomputable def over_turning (p z w : ℝ) : ℝ := goes_round (turning p) (passing (turning p) (p ^ 2 / 2 - z)) (p ^ 2 / 2 - z - w)

theorem under_shape {c S a z w e M : ℝ} (c0 : 0 < c) (S0 : 0 < S) (M0 : 0 < M) (ha : 2 * a = 3 / 2 * S * c - S) (z0 : 0 ≤ z) (w0 : 0 ≤ w)
    (hc : z + w ≤ c) (e0 : 0 ≤ e) (e1 : e ≤ M * z ^ 2) (e2 : e ≤ S) :
    |(S + e) * ((S + e + 2 * a) * (2 * (c - z) - w) - (S + e) * (3 * (c - z) ^ 2 - 3 * (c - z) * w + w ^ 2)) - 3 / 2 * c * S ^ 2 * (2 * z + w)| ≤
      (2 * S * (8 * S + 4 * c * M * (1 + 3 / 2 * c)) + 3 * M * S * c ^ 2) * (2 * z + w) ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * z + w := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by linarith
  have zG : z ≤ G := by linarith
  have wG : w ≤ G := by linarith
  have zz : z ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ z0 zG 2
  have ww : w ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w0 wG 2
  have zw : z * w ≤ G ^ 2 := by rw [sq]; exact mul_le_mul zG wG w0 G0
  have eG : e ≤ M * G ^ 2 := e1.trans (mul_le_mul_of_nonneg_left zz M0.le)
  have MG : 0 ≤ M * G ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = c - z := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by linarith
  have mc : m ≤ c := by linarith
  have k1 : |1 - 3 / 2 * m| ≤ 1 + 3 / 2 * c := by rw [abs_le]; constructor <;> linarith
  have k2 : |3 * m - 1| ≤ 2 * (1 + 3 / 2 * c) := by rw [abs_le]; constructor <;> linarith
  have i : (S + e) * ((S + e + 2 * a) * (2 * (c - z) - w) - (S + e) * (3 * (c - z) ^ 2 - 3 * (c - z) * w + w ^ 2)) - 3 / 2 * c * S ^ 2 * (2 * z + w) =
      (S + e) * (-(3 * S * z ^ 2) + 2 * m * e * (1 - 3 / 2 * m) - 3 * S * (z * w) + e * w * (3 * m - 1) - (S + e) * w ^ 2) +
        e * (3 / 2 * S * c * G) := by
    rw [ha, hG, hm]
    ring
  rw [i, ← hG]
  have b1 : |2 * m * e * (1 - 3 / 2 * m)| ≤ 2 * c * (M * G ^ 2) * (1 + 3 / 2 * c) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m * e)]
    exact mul_le_mul (mul_le_mul (by linarith) eG e0 (by linarith)) k1 (abs_nonneg _) (by positivity)
  have b2 : |e * w * (3 * m - 1)| ≤ M * G ^ 2 * c * (2 * (1 + 3 / 2 * c)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e * w)]
    exact mul_le_mul (mul_le_mul eG (by linarith) w0 MG) k2 (abs_nonneg _) (by positivity)
  have b3 : (S + e) * w ^ 2 ≤ 2 * S * G ^ 2 := mul_le_mul (by linarith) ww (sq_nonneg _) (by linarith)
  have b3' : 0 ≤ (S + e) * w ^ 2 := by positivity
  have b4 : 3 * S * z ^ 2 ≤ 3 * S * G ^ 2 := mul_le_mul_of_nonneg_left zz (by linarith)
  have b4' : 0 ≤ 3 * S * z ^ 2 := by positivity
  have b5 : 3 * S * (z * w) ≤ 3 * S * G ^ 2 := mul_le_mul_of_nonneg_left zw (by linarith)
  have b5' : 0 ≤ 3 * S * (z * w) := by positivity
  have R : |-(3 * S * z ^ 2) + 2 * m * e * (1 - 3 / 2 * m) - 3 * S * (z * w) + e * w * (3 * m - 1) - (S + e) * w ^ 2| ≤
      (8 * S + 4 * c * M * (1 + 3 / 2 * c)) * G ^ 2 := by
    have := abs_le.mp b1
    have := abs_le.mp b2
    rw [abs_le]
    constructor <;> linarith
  have last : e * (3 / 2 * S * c * G) ≤ 3 * M * S * c ^ 2 * G ^ 2 := by
    have g2 : 3 / 2 * S * c * G ≤ 3 / 2 * S * c * (2 * c) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (mul_le_mul eG g2 (by positivity) MG).trans (le_of_eq ?_)
    ring
  have last' : 0 ≤ e * (3 / 2 * S * c * G) := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ S + e), abs_of_nonneg last']
  have := mul_le_mul (by linarith : S + e ≤ 2 * S) R (abs_nonneg _) (by linarith)
  linarith

theorem under_least {c S a z w e : ℝ} (S0 : 0 < S) (ha : 2 * a = 3 / 2 * S * c - S) (z0 : 0 ≤ z) (w0 : 0 ≤ w)
    (hz : z ≤ c / 2) (hc : z + w ≤ c) (e0 : 0 ≤ e) (hk : |e * (1 - 3 / 2 * (c - z))| ≤ 1 / 2 * S * z) :
    S ^ 2 * c / 4 * (2 * z + w) ≤
      (S + e) * ((S + e + 2 * a) * (2 * (c - z) - w) - (S + e) * (3 * (c - z) ^ 2 - 3 * (c - z) * w + w ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = c - z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 3 / 2 * S * z + e * (1 - 3 / 2 * (c - z)) := ⟨_, rfl⟩
  have d1 : S * z ≤ d := by have := (abs_le.mp hk).1; linarith
  have m0 : 0 ≤ m := by linarith
  have mw : 0 ≤ m - w := by linarith
  have Sz : 0 ≤ S * z := by positivity
  have i : (S + e + 2 * a) * (2 * (c - z) - w) - (S + e) * (3 * (c - z) ^ 2 - 3 * (c - z) * w + w ^ 2) =
      m * d + (m - w) * d + 1 / 2 * (S + e) * m * w + (S + e) * w * (m - w) := by
    rw [ha, hd, hm]
    ring
  rw [i]
  have a1 : m * (S * z) ≤ m * d := mul_le_mul_of_nonneg_left d1 m0
  have a2 : 0 ≤ (m - w) * d := mul_nonneg mw (Sz.trans d1)
  have a3 : 0 ≤ (S + e) * w * (m - w) := by positivity
  have a4 : 1 / 2 * S * m * w ≤ 1 / 2 * (S + e) * m * w := by
    have : 0 ≤ 1 / 2 * e * m * w := by positivity
    linarith
  have a5 : S * c / 4 * (2 * z + w) ≤ 1 / 2 * S * m * (2 * z + w) :=
    mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left (by linarith : c / 2 ≤ m) S0.le; linarith) (by linarith)
  have a6 : S * c / 4 * (2 * z + w) ≤ m * d + (m - w) * d + 1 / 2 * (S + e) * m * w + (S + e) * w * (m - w) := by linarith
  have a7 : 0 ≤ m * d + (m - w) * d + 1 / 2 * (S + e) * m * w + (S + e) * w * (m - w) :=
    (by have : 0 ≤ c := by linarith
        positivity : 0 ≤ S * c / 4 * (2 * z + w)).trans a6
  calc S ^ 2 * c / 4 * (2 * z + w) = S * (S * c / 4 * (2 * z + w)) := by ring
    _ ≤ S * (m * d + (m - w) * d + 1 / 2 * (S + e) * m * w + (S + e) * w * (m - w)) := mul_le_mul_of_nonneg_left a6 S0.le
    _ ≤ (S + e) * (m * d + (m - w) * d + 1 / 2 * (S + e) * m * w + (S + e) * w * (m - w)) := mul_le_mul_of_nonneg_right (by linarith) a7

theorem over_shape {c S a z w e M d : ℝ} (c0 : 0 < c) (S0 : 0 < S) (M0 : 0 < M) (d0 : 0 < d) (hd : 1 - c + a ^ 2 * c ^ 2 = d) (a1 : 2 * a ^ 2 * c ≤ 1)
    (z0 : 0 ≤ z) (w0 : 0 ≤ w) (hc : z + w ≤ c) (e0 : 0 ≤ e) (e1 : e ≤ M * z ^ 2) :
    0 < 1 - (c - z - w) + a ^ 2 * (c - z - w) ^ 2 ∧ |goes_round a (a + (S + e)) (c - z - w) - goes_round a (a + S) c| ≤
      ((M * c * (1 + c) + S) / d + |a + S - S * c| * (1 + a ^ 2 * c) / d ^ 2) * (2 * z + w) := by
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * z + w := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = c - z - w := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by linarith
  have v0 : 0 ≤ c - u := by linarith
  have vG : c - u ≤ G := by linarith
  have u0 : 0 ≤ u := by linarith
  have D : 1 - u + a ^ 2 * u ^ 2 - d = (c - u) * (1 - 2 * a ^ 2 * c + a ^ 2 * (c - u)) := by rw [← hd]; ring
  have t : 0 ≤ 1 - 2 * a ^ 2 * c + a ^ 2 * (c - u) := by have : 0 ≤ a ^ 2 * (c - u) := by positivity
                                                         linarith
  have t1 : 1 - 2 * a ^ 2 * c + a ^ 2 * (c - u) ≤ 1 + a ^ 2 * c := by
    have : 0 ≤ a ^ 2 * u := by positivity
    have : 0 ≤ a ^ 2 * c := by positivity
    linarith
  have D0 : 0 ≤ 1 - u + a ^ 2 * u ^ 2 - d := by rw [D]; positivity
  have D1 : 1 - u + a ^ 2 * u ^ 2 - d ≤ G * (1 + a ^ 2 * c) := by rw [D]; exact mul_le_mul vG t1 t G0
  rw [← hu, ← hG]
  have pos : 0 < 1 - u + a ^ 2 * u ^ 2 := by linarith
  refine ⟨pos, ?_⟩
  unfold goes_round
  rw [hd]
  have n : |e * (1 - u) + S * (c - u)| ≤ (M * c * (1 + c) + S) * G := by
    have e2 : e ≤ M * c * G := e1.trans (by
      have : z * z ≤ c * G := mul_le_mul (by linarith) (by linarith) z0 c0.le
      calc M * z ^ 2 = M * (z * z) := by ring
        _ ≤ M * (c * G) := mul_le_mul_of_nonneg_left this M0.le
        _ = M * c * G := by ring)
    have b1 : |e * (1 - u)| ≤ M * c * G * (1 + c) := by
      rw [abs_mul, abs_of_nonneg e0]
      exact mul_le_mul e2 (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)
    have b2 : |S * (c - u)| ≤ S * G := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left vG S0.le
    refine (abs_add_le _ _).trans ?_
    linarith
  generalize hE : 1 - u + a ^ 2 * u ^ 2 = E at *
  have i : (a + (S + e) - (a + (S + e) - a) * u) / E - (a + S - (a + S - a) * c) / d =
      (e * (1 - u) + S * (c - u)) / E - (a + S - S * c) * ((E - d) / (E * d)) := by
    field_simp
    ring
  rw [i]
  have dE : d ≤ E := by linarith
  have b1 : |(e * (1 - u) + S * (c - u)) / E| ≤ (M * c * (1 + c) + S) * G / d := by
    rw [abs_div, abs_of_pos pos]
    exact div_le_div₀ (by positivity) n d0 dE
  have b2 : |(a + S - S * c) * ((E - d) / (E * d))| ≤ |a + S - S * c| * (G * (1 + a ^ 2 * c) / d ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) D1 (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right dE d0.le)
  refine (abs_sub _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

section
variable {p : ℝ} (h1 : 1 < p) (h2 : p < 2)
include h1 h2

theorem turning_close : ∃ C l z₁, Close (under_turning p) (over_turning p) (p ^ 2 / 2) (12 / p ^ 4) (8 / (p * (4 - p ^ 2))) C l z₁ ∧
    ∀ z, 0 < z → z ≤ z₁ → (passing (turning p) (p ^ 2 / 2 - z) - turning p) ^ 2 * (p ^ 2 / 2 - z) ^ 2 * (1 - (p ^ 2 / 2 - z)) +
      2 * turning p * (passing (turning p) (p ^ 2 / 2 - z) - turning p) * (p ^ 2 / 2 - z) ^ 2 = 1 := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  have q1 : 1 < p ^ 2 := by nlinarith
  obtain ⟨t1, _, _, t4⟩ := at_top h1 h2
  obtain ⟨M, y₁, M0, y0, y4, near⟩ := beside_top h1 h2
  have cp := passing_continuous h1 h2
  have c0 : 0 < p ^ 2 / 2 := by positivity
  have S0 : 0 < 4 / p ^ 3 := by positivity
  have d0 : 0 < ((4 - p ^ 2) / (4 * p)) ^ 2 := by positivity
  have ha : 2 * turning p = 3 / 2 * (4 / p ^ 3) * (p ^ 2 / 2) - 4 / p ^ 3 := by unfold turning; field_simp; ring
  have a1 : 2 * turning p ^ 2 * (p ^ 2 / 2) ≤ 1 := by
    have : 2 * turning p ^ 2 * (p ^ 2 / 2) = (3 * p ^ 2 - 4) ^ 2 / (4 * p ^ 4) := by unfold turning; field_simp; ring
    rw [this, div_le_one (by positivity)]
    nlinarith
  have g0 : goes_round (turning p) (turning p + 4 / p ^ 3) (p ^ 2 / 2) = 8 / (p * (4 - p ^ 2)) := by
    unfold goes_round
    rw [t1]
    unfold turning
    field_simp
    ring
  have κ : 3 / 2 * (p ^ 2 / 2) * (4 / p ^ 3) ^ 2 = 12 / p ^ 4 := by field_simp; norm_num
  have k0 : 0 < 1 + 3 / 2 * (p ^ 2 / 2) := by positivity
  set k := 1 + 3 / 2 * (p ^ 2 / 2) with hk
  set S := 4 / p ^ 3 with hS
  have all : ∀ z, 0 ≤ z → z ≤ min y₁ (min 1 (S / (2 * M * k))) → ∃ e, 0 ≤ e ∧ e ≤ M * z ^ 2 ∧ e ≤ S ∧
      |e * (1 - 3 / 2 * (p ^ 2 / 2 - z))| ≤ 1 / 2 * S * z ∧ passing (turning p) (p ^ 2 / 2 - z) = turning p + (S + e) := by
    intro z hz hz1
    have z1 : z ≤ y₁ := hz1.trans (min_le_left _ _)
    have z2 : z ≤ 1 := hz1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have z3 : z ≤ S / (2 * M * k) := hz1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at z3
    obtain ⟨_, _, n1, n2⟩ := near z hz z1
    rw [t4] at n1 n2
    have big : M * z ^ 2 * k ≤ 1 / 2 * S * z := by
      have := mul_le_mul_of_nonneg_right z3 hz
      linarith
    have kk : |1 - 3 / 2 * (p ^ 2 / 2 - z)| ≤ k := by rw [abs_le]; constructor <;> linarith
    refine ⟨passing (turning p) (p ^ 2 / 2 - z) - (turning p + S), n1, n2, ?_, ?_, by ring⟩
    · have a : M * z ^ 2 ≤ M * z ^ 2 * k := le_mul_of_one_le_right (by positivity) (by rw [hk]; linarith)
      have b : 1 / 2 * S * z ≤ 1 / 2 * S * 1 := mul_le_mul_of_nonneg_left z2 (by positivity)
      linarith
    · rw [abs_mul, abs_of_nonneg n1]
      exact (mul_le_mul n2 kk (abs_nonneg _) (by positivity)).trans big
  have zp : 0 < min y₁ (min 1 (S / (2 * M * k))) := by positivity
  refine ⟨(2 * S * (8 * S + 4 * (p ^ 2 / 2) * M * k) + 3 * M * S * (p ^ 2 / 2) ^ 2) +
      ((M * (p ^ 2 / 2) * (1 + p ^ 2 / 2) + S) / ((4 - p ^ 2) / (4 * p)) ^ 2 +
        |turning p + S - S * (p ^ 2 / 2)| * (1 + turning p ^ 2 * (p ^ 2 / 2)) / (((4 - p ^ 2) / (4 * p)) ^ 2) ^ 2),
    S ^ 2 * (p ^ 2 / 2) / 4, min y₁ (min 1 (S / (2 * M * k))), ?_, fun z hz hz1 => (near z hz.le (hz1.trans (min_le_left _ _))).1⟩
  refine ⟨zp, by positivity, ?_, by positivity, c0, ?_, ?_, ?_, ?_⟩
  · rw [← κ]
    have : 0 < (p ^ 2 / 2) * S ^ 2 := by positivity
    linarith
  · intro z w hz hz1 hw hzw
    obtain ⟨e, e0, e1, e2, e3, e4⟩ := all z hz.le hz1
    have G0 : 0 < 2 * z + w := by linarith
    have z4 : z ≤ p ^ 2 / 2 / 2 := by have := hz1.trans (min_le_left _ _); linarith
    have u := under_shape c0 S0 M0 ha hz.le hw.le hzw e0 e1 e2
    have l := under_least S0 ha hz.le hw.le z4 hzw e0 e3
    have o := (over_shape c0 S0 M0 d0 t1 a1 hz.le hw.le hzw e0 e1).2
    unfold under_turning over_turning
    rw [e4, add_sub_cancel_left, ← κ, ← g0]
    have x1 : 0 ≤ 2 * S * (8 * S + 4 * (p ^ 2 / 2) * M * k) + 3 * M * S * (p ^ 2 / 2) ^ 2 := by positivity
    have x2 : 0 ≤ (M * (p ^ 2 / 2) * (1 + p ^ 2 / 2) + S) / ((4 - p ^ 2) / (4 * p)) ^ 2 +
        |turning p + S - S * (p ^ 2 / 2)| * (1 + turning p ^ 2 * (p ^ 2 / 2)) / (((4 - p ^ 2) / (4 * p)) ^ 2) ^ 2 := by positivity
    refine ⟨u.trans ?_, l, o.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right x2) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left x1) G0.le
  · intro z
    unfold under_turning
    fun_prop
  · intro z
    unfold over_turning goes_round
    fun_prop
  · intro w hw hw1
    have s0 : passing (turning p) (p ^ 2 / 2 - 0) = turning p + S := by rw [sub_zero, t4]
    have dd := (over_shape c0 S0 M0 d0 t1 a1 le_rfl hw.le (by linarith) le_rfl (by simp : (0 : ℝ) ≤ M * 0 ^ 2)).1
    refine ⟨?_, ?_, ?_⟩
    · unfold under_turning
      rw [s0, add_sub_cancel_left, ha]
      have : S * ((S + (3 / 2 * S * (p ^ 2 / 2) - S)) * (2 * (p ^ 2 / 2 - 0) - w) - S * (3 * (p ^ 2 / 2 - 0) ^ 2 - 3 * (p ^ 2 / 2 - 0) * w + w ^ 2)) =
          S ^ 2 * w * (3 / 2 * (p ^ 2 / 2) - w) := by ring
      rw [this]
      exact mul_pos (by positivity) (by linarith)
    · unfold under_turning
      fun_prop
    · unfold over_turning goes_round
      have n1 : ContinuousAt (fun z : ℝ => passing (turning p) (p ^ 2 / 2 - z) - (passing (turning p) (p ^ 2 / 2 - z) - turning p) * (p ^ 2 / 2 - z - w)) 0 := by
        fun_prop
      have n2 : ContinuousAt (fun z : ℝ => 1 - (p ^ 2 / 2 - z - w) + turning p ^ 2 * (p ^ 2 / 2 - z - w) ^ 2) 0 := by fun_prop
      exact n1.div n2 dd.ne'

omit h1 h2 in
/-- One half of such a way, told as in `Close`. -/
theorem leg_is {us z : ℝ} (eq : (passing (turning p) (p ^ 2 / 2 - z) - turning p) ^ 2 * (p ^ 2 / 2 - z) ^ 2 * (1 - (p ^ 2 / 2 - z)) +
    2 * turning p * (passing (turning p) (p ^ 2 / 2 - z) - turning p) * (p ^ 2 / 2 - z) ^ 2 = 1) :
    half (under_turning p) (over_turning p) z √(p ^ 2 / 2 - us - z) = round_leg (turning p) us (p ^ 2 / 2 - z) := by
  unfold half round_leg
  rw [show p ^ 2 / 2 - us - z = p ^ 2 / 2 - z - us by ring]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy => ?_)
  rw [uIoc_of_le (sqrt_nonneg _)] at hy
  have y0 : 0 < y := hy.1
  have e : depth (turning p) (passing (turning p) (p ^ 2 / 2 - z)) (p ^ 2 / 2 - z - y ^ 2) = y ^ 2 * under_turning p z (y ^ 2) := by
    unfold depth under_turning
    linear_combination -eq
  rw [e, sqrt_mul (sq_nonneg y), sqrt_sq y0.le]
  unfold over_turning
  rw [show 2 * y * goes_round (turning p) (passing (turning p) (p ^ 2 / 2 - z)) (p ^ 2 / 2 - z - y ^ 2) =
    y * (2 * goes_round (turning p) (passing (turning p) (p ^ 2 / 2 - z)) (p ^ 2 / 2 - z - y ^ 2)) by ring, mul_div_mul_left _ _ y0.ne']

/-- One half of a way round a hole that turns. -/
theorem turning_leg {us : ℝ} (hs : 0 < us) (hs1 : us < p ^ 2 / 2) :
    ∃ A, Tendsto (fun z => round_leg (turning p) us (p ^ 2 / 2 - z) + 1 / (√3 * (4 - p ^ 2) / (4 * p)) * log z) (𝓝[>] 0) (𝓝 A) := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  obtain ⟨C, l, z₁, P, eq⟩ := turning_close h1 h2
  obtain ⟨A, hA⟩ := P.leg (X := p ^ 2 / 2 - us) (by linarith) (by linarith)
  refine ⟨A, hA.congr' ?_⟩
  have small : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ≤ z₁ := nhdsWithin_le_nhds (Iic_mem_nhds P.z_pos)
  filter_upwards [small, self_mem_nhdsWithin] with z hz hz0
  have r3 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have r : 8 / (p * (4 - p ^ 2)) / √(12 / p ^ 4) = 1 / (√3 * (4 - p ^ 2) / (4 * p)) := by
    have : √(12 / p ^ 4) = 2 * √3 / p ^ 2 := by
      rw [show 12 / p ^ 4 = (2 * √3 / p ^ 2) ^ 2 by rw [div_pow, mul_pow, sq_sqrt (by norm_num)]; ring]
      exact sqrt_sq (by positivity)
    rw [this]
    field_simp
    norm_num
  rw [r]
  congr 1
  exact leg_is (eq z hz0 hz)

/-- The rings of a hole that turns, in the plane of its gas: for each angle `θ` that light turns by more, it passes `e ^ (-θ √3 (4 - p²) / (4 p))` times as
far from the edge of the dark, in the limit, where light goes round at `2 / p²` radii. -/
theorem turning_rings {us ue ψ θ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < p ^ 2 / 2) (he : 0 < ue) (he1 : ue < p ^ 2 / 2)
    (h3 : ∀ k, m k < p ^ 2 / 2) (hm : Tendsto m atTop (𝓝 (p ^ 2 / 2)))
    (h4 : ∀ k : ℕ, round_leg (turning p) us (m k) + round_leg (turning p) ue (m k) = ψ + θ * k) :
    Tendsto (fun k => (passing (turning p) (m (k + 1)) - passing (turning p) (p ^ 2 / 2)) / (passing (turning p) (m k) - passing (turning p) (p ^ 2 / 2)))
      atTop (𝓝 (exp (-(θ * (√3 * (4 - p ^ 2) / (4 * p)))))) := by
  have p0 : 0 < p := by linarith
  have q : 0 < 4 - p ^ 2 := by nlinarith
  have r3 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  set z : ℕ → ℝ := fun k => p ^ 2 / 2 - m k with hz
  have z0 : ∀ k, 0 < z k := fun k => sub_pos.mpr (h3 k)
  have mz : ∀ k, m k = p ^ 2 / 2 - z k := fun k => by simp only [hz]; ring
  have zl : Tendsto z atTop (𝓝 0) := by
    have := hm.const_sub (p ^ 2 / 2)
    rw [sub_self] at this
    exact this
  have zw : Tendsto z atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨zl, Eventually.of_forall z0⟩
  obtain ⟨A, hA⟩ := turning_leg h1 h2 hs hs1
  obtain ⟨B, hB⟩ := turning_leg h1 h2 he he1
  have g0 : 0 < √3 * (4 - p ^ 2) / (4 * p) := by positivity
  generalize √3 * (4 - p ^ 2) / (4 * p) = g at *
  have l := (hA.add hB).comp zw
  have D : Tendsto (fun k => log (z (k + 1)) - log (z k)) atTop (𝓝 (-(θ * g) / 2)) := by
    have := (((l.comp (tendsto_add_atTop_nat 1)).sub l).sub_const θ).mul_const (g / 2)
    rw [sub_self, zero_sub] at this
    refine (this.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
    have a := h4 k
    have b := h4 (k + 1)
    push_cast at b
    simp only [Function.comp_apply, ← mz]
    have e : ∀ x : ℝ, 1 / g * x * g = x := fun x => by field_simp
    linear_combination g / 2 * b - g / 2 * a + e (log (z (k + 1))) - e (log (z k))
  have R : Tendsto (fun k => (z (k + 1) / z k) ^ 2) atTop (𝓝 (exp (-(θ * g)))) := by
    have := ((continuous_exp.tendsto _).comp D).pow 2
    rw [← exp_natCast_mul] at this
    refine (this.congr fun k => ?_).trans (le_of_eq ?_)
    · simp only [Function.comp_apply]
      rw [exp_sub, exp_log (z0 _), exp_log (z0 _)]
    · congr 2; push_cast; ring
  obtain ⟨M, z₁, _, z10, z14, near⟩ := beside_top h1 h2
  obtain ⟨cH, H0⟩ := steep_continuous h1 h2
  have Hl : Tendsto (fun k => steep p (z k)) atTop (𝓝 (p * (4 - p ^ 2) / 4)) := by rw [← H0]; exact cH.tendsto.comp zl
  have Jl : Tendsto (fun k => 16 / p ^ 6 * (p ^ 2 / 2 - z k + p ^ 2 / 4)) atTop (𝓝 (16 / p ^ 6 * (p ^ 2 / 2 - 0 + p ^ 2 / 4))) :=
    ((zl.const_sub _).add_const _).const_mul _
  have J0 : 16 / p ^ 6 * (p ^ 2 / 2 - 0 + p ^ 2 / 4) ≠ 0 := by rw [sub_zero]; positivity
  have H1 : 0 < p * (4 - p ^ 2) / 4 := by positivity
  have fl := Jl.div Hl H1.ne'
  have f0 : 16 / p ^ 6 * (p ^ 2 / 2 - 0 + p ^ 2 / 4) / (p * (4 - p ^ 2) / 4) ≠ 0 := div_ne_zero J0 H1.ne'
  have F := (fl.comp (tendsto_add_atTop_nat 1)).div fl f0
  rw [div_self f0] at F
  have by_z : ∀ᶠ k in atTop, passing (turning p) (m k) - passing (turning p) (p ^ 2 / 2) =
      z k ^ 2 * (16 / p ^ 6 * (p ^ 2 / 2 - z k + p ^ 2 / 4) / steep p (z k)) ∧ 0 < 16 / p ^ 6 * (p ^ 2 / 2 - z k + p ^ 2 / 4) / steep p (z k) := by
    filter_upwards [Hl.eventually (lt_mem_nhds H1), zl.eventually (gt_mem_nhds z10)] with k h hk
    have i := (near (z k) (z0 k).le hk.le).2.1
    have j : 0 < p ^ 2 / 2 - z k + p ^ 2 / 4 := by have : 0 < p ^ 2 := by positivity
                                                   linarith
    refine ⟨?_, by positivity⟩
    rw [mz k, ← mul_div_assoc, eq_div_iff h.ne']
    exact i
  have := R.mul F
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [by_z, (tendsto_add_atTop_nat 1).eventually by_z] with k a b
  rw [a.1, b.1]
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_pow, div_mul_div_comm]

end

/-- For a hole that does not turn it is what `Ring.lean` has: light goes round at 1.5 radii, and the number is 1. -/
theorem still_rings : turning (2 / √3) = 0 ∧ 2 / (2 / √3) ^ 2 = 3 / 2 ∧ √3 * (4 - (2 / √3) ^ 2) / (4 * (2 / √3)) = 1 := by
  have r : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have r3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  unfold turning
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_pow, r] <;> field_simp <;> norm_num

/-- For light that goes with a faster and faster hole the number goes to 0. -/
theorem fastest_rings : Tendsto (fun p : ℝ => √3 * (4 - p ^ 2) / (4 * p)) (𝓝 2) (𝓝 0) ∧ turning 2 = 1 / 2 := by
  constructor
  · have n1 : ContinuousAt (fun p : ℝ => √3 * (4 - p ^ 2)) 2 := by fun_prop
    have n2 : ContinuousAt (fun p : ℝ => 4 * p) 2 := by fun_prop
    have h : ContinuousAt (fun p : ℝ => √3 * (4 - p ^ 2) / (4 * p)) 2 := n1.div n2 (by norm_num)
    have e : √3 * (4 - (2 : ℝ) ^ 2) / (4 * 2) = 0 := by norm_num
    exact e ▸ h.tendsto
  · unfold turning
    norm_num

end BlackHole
