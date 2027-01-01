import BlackHole.Ring

/-!
The rings of any round hole. `Ring.lean` has them for one kind; here is why there are rings that thin out by the same part each time wherever light
can go round at all, and by how much: only how sharply the hill is curved there tells it, on which the light turns back.

A way of light, by 1 over how far out it is, goes by `(du/dangle)² = 1/b² - V u`, with a `V` for each kind of hole. Light can go round where `V` has
a top. Here that is at `c`, and `V` falls off from it as `(c - u)² q u` (`Peak`). Then the angle that light turns by which turns back at `c - z`
grows as `-ln z / √(q c)` for each half of its way (`leg_any`), and each next ring is thinner by `e ^ (-π √(q c))` (`rings_of_any`).

For a hole with a charge, `charged`: the more of it, the slower they thin out. With none it is by 23.14, and with as much as a hole can have by
`e ^ (π / √2)`, 9.2.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- A hill with its top at `c`, which falls off from there as `(c - u)² q u`, all the way out to `u = 0`. -/
structure Peak (V q : ℝ → ℝ) (c L : ℝ) : Prop where
  c_pos : 0 < c
  smooth : Continuous V
  shape : ∀ u, V c - V u = (c - u) ^ 2 * q u
  pos : ∀ u ∈ Icc 0 c, 0 < q u
  even : ∀ u ∈ Icc 0 c, ∀ v ∈ Icc 0 c, |q u - q v| ≤ L * |u - v|

/-- The angle that light turns by from where it turns back, at `m`, to where `u` is `Y²` less. It is the sum of `du / √(V m - V u)`, with `u` as
`m - y²`, so that nothing in it is endless. -/
noncomputable def sweep (V : ℝ → ℝ) (m Y : ℝ) : ℝ := ∫ y in (0 : ℝ)..Y, 2 * y / √(V m - V (m - y ^ 2))

/-- Two roots that are both at least `s`. -/
theorem roots_near {a b s : ℝ} (hs : 0 < s) (ha : s ^ 2 ≤ a) (hb : s ^ 2 ≤ b) : |2 / √a - 2 / √b| ≤ |a - b| / s ^ 3 := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have pa : s ≤ √a := le_sqrt_of_sq_le ha
  have pb : s ≤ √b := le_sqrt_of_sq_le hb
  have qa : 0 < √a := lt_of_lt_of_le hs pa
  have qb : 0 < √b := lt_of_lt_of_le hs pb
  have e : 2 / √a - 2 / √b = (b - a) * (2 / (√a * √b * (√a + √b))) := by
    have h : b - a = (√b - √a) * (√a + √b) := by
      have := sq_sqrt a0.le
      have := sq_sqrt b0.le
      linarith [show (√b - √a) * (√a + √b) = √b ^ 2 - √a ^ 2 by ring]
    rw [h]
    field_simp
  rw [e, abs_mul, abs_sub_comm b a, div_eq_mul_one_div |a - b|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have ab : s * s ≤ √a * √b := mul_le_mul pa pb hs.le qa.le
  have low : s * s * (s + s) ≤ √a * √b * (√a + √b) := mul_le_mul ab (add_le_add pa pb) (by positivity) (by positivity)
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show s * s * (s + s) = 2 * s ^ 3 by ring]

section
variable {V q : ℝ → ℝ} {c L : ℝ} (P : Peak V q c L)
include P

theorem Peak.at_edge : 0 < q c := P.pos c ⟨P.c_pos.le, le_rfl⟩

/-- On its way it is nowhere less steep than some part of what it is at the top. -/
theorem Peak.least : ∃ k, 0 < k ∧ ∀ u ∈ Icc 0 c, k ≤ q u := by
  have h : ContinuousOn q (Icc 0 c) := by
    have l : LipschitzOnWith (Real.toNNReal L) q (Icc 0 c) := LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (P.even u hu v hv).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
    exact l.continuousOn
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨c, P.c_pos.le, le_rfl⟩ h
  exact ⟨q u, P.pos u hu, fun v hv => hm hv⟩

theorem Peak.L_nonneg : 0 ≤ L := by
  have := P.even c ⟨P.c_pos.le, le_rfl⟩ 0 ⟨le_rfl, P.c_pos.le⟩
  rw [sub_zero, abs_of_pos P.c_pos] at this
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) P.c_pos

/-- What is under the root, for each part of the way. -/
noncomputable def under (V : ℝ → ℝ) (m w : ℝ) : ℝ := (V m - V (m - w)) / w

omit P in
theorem sweep_term {m y : ℝ} (hy : 0 < y) : 2 * y / √(V m - V (m - y ^ 2)) = 2 / √(under V m (y ^ 2)) := by
  have y2 : 0 < y ^ 2 := by positivity
  unfold under
  rw [sqrt_div' _ y2.le, sqrt_sq hy.le, div_div_eq_mul_div]

theorem Peak.under_near {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : z + w ≤ c) :
    |under V (c - z) w - q c * (2 * z + w)| ≤ 2 * L * (2 * z + w) ^ 2 ∧
      (2 * z + w) * q (c - z - w) - L * z ^ 2 ≤ under V (c - z) w := by
  have L0 := P.L_nonneg
  have u0 : c - z - w ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have m0 : c - z ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have e : under V (c - z) w = (2 * z + w) * q (c - z - w) + z ^ 2 * ((q (c - z - w) - q (c - z)) / w) := by
    have a := P.shape (c - z)
    have b := P.shape (c - z - w)
    unfold under
    field_simp
    linear_combination b - a
  have d : |(q (c - z - w) - q (c - z)) / w| ≤ L := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine (P.even _ u0 _ m0).trans (le_of_eq ?_)
    rw [show c - z - w - (c - z) = -w by ring, abs_neg, abs_of_pos hw]
  have g : |q (c - z - w) - q c| ≤ L * (z + w) := by
    refine (P.even _ u0 c ⟨P.c_pos.le, le_rfl⟩).trans (le_of_eq ?_)
    rw [show c - z - w - c = -(z + w) by ring, abs_neg, abs_of_pos (by linarith)]
  have d2 : |z ^ 2 * ((q (c - z - w) - q (c - z)) / w)| ≤ z ^ 2 * L := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul_of_nonneg_left d (sq_nonneg z)
  constructor
  · have g2 : |(2 * z + w) * (q (c - z - w) - q c)| ≤ (2 * z + w) * (L * (z + w)) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * z + w)]
      exact mul_le_mul_of_nonneg_left g (by linarith)
    have s : under V (c - z) w - q c * (2 * z + w) =
        (2 * z + w) * (q (c - z - w) - q c) + z ^ 2 * ((q (c - z - w) - q (c - z)) / w) := by rw [e]; ring
    rw [s]
    refine (abs_add_le _ _).trans ((add_le_add g2 d2).trans ?_)
    have : 0 ≤ L * (5 * z ^ 2 + 5 * (z * w) + w ^ 2) := by positivity
    linarith [show 2 * L * (2 * z + w) ^ 2 - ((2 * z + w) * (L * (z + w)) + z ^ 2 * L) = L * (5 * z ^ 2 + 5 * (z * w) + w ^ 2) by ring]
  · have := (abs_le.mp d2).1
    rw [e]
    linarith

/-- The angle and one that can be summed up are nowhere further from each other than some number. -/
theorem Peak.never_far : ∃ K z₁ s, 0 < z₁ ∧ z₁ ≤ c ∧ 0 < s ∧ 0 ≤ K ∧ ∀ z y, 0 < z → z ≤ z₁ → 0 < y → z + y ^ 2 ≤ c →
    |2 * y / √(V (c - z) - V (c - z - y ^ 2)) - 2 / √(q c * (2 * z + y ^ 2))| ≤ K ∧
      s * y ^ 2 ≤ under V (c - z) (y ^ 2) := by
  obtain ⟨k, k0, hk⟩ := P.least
  have L0 := P.L_nonneg
  have c0 := P.c_pos
  refine ⟨8 * L / k ^ 2 * √(k * c), min c (k / (L + 1)), k / 2, lt_min c0 (by positivity), min_le_left _ _, by positivity, by positivity,
    fun z y hz hz1 hy hzy => ?_⟩
  have w0 : 0 < y ^ 2 := by positivity
  obtain ⟨near, low⟩ := P.under_near hz w0 hzy
  have Lz : L * z ≤ k := by
    have a : z ≤ k / (L + 1) := hz1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at a
    linarith
  have G0 : 0 < 2 * z + y ^ 2 := by linarith
  have big : k / 2 * (2 * z + y ^ 2) ≤ under V (c - z) (y ^ 2) := by
    have a : (2 * z + y ^ 2) * k ≤ (2 * z + y ^ 2) * q (c - z - y ^ 2) :=
      mul_le_mul_of_nonneg_left (hk _ ⟨by linarith, by linarith⟩) G0.le
    have b : L * z * z ≤ k * z := mul_le_mul_of_nonneg_right Lz hz.le
    have d : 0 ≤ k * y ^ 2 := by positivity
    linarith [show L * z ^ 2 = L * z * z by ring]
  have big2 : k / 2 * (2 * z + y ^ 2) ≤ q c * (2 * z + y ^ 2) := by
    have := hk c ⟨c0.le, le_rfl⟩
    exact mul_le_mul_of_nonneg_right (by linarith) G0.le
  refine ⟨?_, ?_⟩
  · rw [sweep_term hy]
    obtain ⟨s, hs⟩ : ∃ s, s = √(k / 2 * (2 * z + y ^ 2)) := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr (by positivity)
    have s2 : s ^ 2 = k / 2 * (2 * z + y ^ 2) := by rw [hs]; exact sq_sqrt (by positivity)
    have sm : s ≤ √(k * c) := by
      rw [hs]
      refine sqrt_le_sqrt ?_
      have : k * (z + y ^ 2) ≤ k * c := mul_le_mul_of_nonneg_left hzy k0.le
      have : 0 ≤ k * y ^ 2 := by positivity
      linarith
    refine (roots_near s0 (by rw [s2]; exact big) (by rw [s2]; exact big2)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine near.trans ?_
    have G : 2 * z + y ^ 2 = 2 * s ^ 2 / k := by rw [s2]; field_simp
    have : 8 * L / k ^ 2 * s * s ^ 3 ≤ 8 * L / k ^ 2 * √(k * c) * s ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm (by positivity)) (by positivity)
    refine le_trans (le_of_eq ?_) this
    rw [G]
    field_simp
    ring
  · have : 0 ≤ k * z := by positivity
    linarith

omit P in
theorem plain_term (P : Peak V q c L) (z y : ℝ) : 2 / √(q c * (2 * z + y ^ 2)) = 1 / √(q c) * (2 / √(2 * z + y ^ 2)) := by
  rw [sqrt_mul P.at_edge.le]
  have := sqrt_pos.mpr P.at_edge
  rw [div_mul_div_comm, one_mul]

theorem Peak.plain_continuous {z : ℝ} (hz : 0 < z) : Continuous fun y : ℝ => 2 / √(q c * (2 * z + y ^ 2)) :=
  continuous_const.div (by fun_prop) fun y => (sqrt_pos.mpr (mul_pos P.at_edge (by positivity))).ne'

theorem Peak.measurable (m : ℝ) : Measurable fun y : ℝ => 2 * y / √(V m - V (m - y ^ 2)) := by
  have := P.smooth
  exact (by fun_prop : Continuous fun y : ℝ => 2 * y).measurable.div (by fun_prop : Continuous fun y : ℝ => √(V m - V (m - y ^ 2))).measurable

theorem Peak.gap_any {Y : ℝ} (hY : 0 ≤ Y) (hY1 : Y ^ 2 < c) :
    Tendsto (fun z => ∫ y in (0 : ℝ)..Y, (2 * y / √(V (c - z) - V (c - z - y ^ 2)) - 2 / √(q c * (2 * z + y ^ 2)))) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..Y, (2 * y / √(V c - V (c - y ^ 2)) - 2 / √(q c * y ^ 2)))) := by
  obtain ⟨K, z₁, s, z0, zc, s0, K0, far⟩ := P.never_far
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ z₁ ∧ z + Y ^ 2 ≤ c := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min z₁ (c - Y ^ 2) := nhdsWithin_le_nhds (Iio_mem_nhds (lt_min z0 (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, by linarith [b.2]⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_ (by simp) ?_
  · filter_upwards [near] with z h
    exact ((P.measurable (c - z)).sub (P.plain_continuous h.1).measurable).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    exact (far z y h.1 h.2.1 hy.1 (by linarith [h.2.2])).1
  · refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le hY] at hy
    have h1 : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
    have h2 : 0 < y ^ 2 := by have := hy.1; positivity
    have Vc := P.smooth
    have h3 : 0 < V c - V (c - y ^ 2) := by
      rw [P.shape, sub_sub_cancel]
      exact mul_pos (by positivity) (P.pos _ ⟨by linarith, by linarith⟩)
    have c1 : ContinuousAt (fun z : ℝ => 2 * y / √(V (c - z) - V (c - z - y ^ 2))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [sub_zero]
      exact (sqrt_pos.mpr h3).ne'
    have c2 : ContinuousAt (fun z : ℝ => 2 / √(q c * (2 * z + y ^ 2))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      rw [mul_zero, zero_add]
      exact (sqrt_pos.mpr (mul_pos P.at_edge h2)).ne'
    have t : Tendsto (fun z : ℝ => 2 * y / √(V (c - z) - V (c - z - y ^ 2)) - 2 / √(q c * (2 * z + y ^ 2))) (𝓝[>] 0)
        (𝓝 (2 * y / √(V (c - 0) - V (c - 0 - y ^ 2)) - 2 / √(q c * (2 * 0 + y ^ 2)))) :=
      (c1.sub c2).tendsto.mono_left nhdsWithin_le_nhds
    simpa using t

/-- One half of the way, from any place `us`: the angle grows with the logarithm of how near to the top the light turns back, and that by
how sharply the hill is curved there. -/
theorem Peak.leg_any {us : ℝ} (hs : 0 < us) (hs1 : us < c) :
    ∃ C, Tendsto (fun z => sweep V (c - z) √(c - z - us) + 1 / √(q c) * log z) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨K, z₁, s, z0, zc, s0, K0, far⟩ := P.never_far
  set Y := √(c - us) with hY
  have Y0 : 0 < Y := sqrt_pos.mpr (by linarith)
  have Y2 : Y ^ 2 = c - us := sq_sqrt (by linarith)
  have hc := P.gap_any Y0.le (by linarith)
  generalize (∫ y in (0 : ℝ)..Y, (2 * y / √(V c - V (c - y ^ 2)) - 2 / √(q c * y ^ 2))) = C at hc
  have toY : Tendsto (fun z : ℝ => √(c - z - us)) (𝓝[>] 0) (𝓝 Y) := by
    have : ContinuousAt (fun z : ℝ => √(c - z - us)) 0 := by fun_prop
    simpa [hY] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ z₁ ∧ z ≤ us := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min z₁ us := nhdsWithin_le_nhds (Iio_mem_nhds (lt_min z0 hs))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, b.2.le⟩
  have ints : ∀ z, 0 < z → z ≤ z₁ → z ≤ us → ∀ X, 0 ≤ X → X ≤ Y →
      IntervalIntegrable (fun y => 2 * y / √(V (c - z) - V (c - z - y ^ 2))) volume 0 X := by
    intro z h h1 h2 X X0 XY
    have g := (P.plain_continuous h).intervalIntegrable (μ := volume) 0 X
    have d : IntervalIntegrable (fun y => 2 * y / √(V (c - z) - V (c - z - y ^ 2)) - 2 / √(q c * (2 * z + y ^ 2))) volume 0 X := by
      refine (intervalIntegrable_const (c := K)).mono_fun'
        ((P.measurable (c - z)).sub (P.plain_continuous h).measurable).aestronglyMeasurable ?_
      rw [uIoc_of_le X0]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
      have : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy.1.le (hy.2.trans XY) 2
      exact (far z y h h1 hy.1 (by linarith)).1
    simpa using d.add g
  -- To the end that stays where it is.
  have fixed : Tendsto (fun z => sweep V (c - z) Y + 1 / √(q c) * log z) (𝓝[>] 0) (𝓝 (C + 1 / √(q c) * (2 * log (2 * Y) - log 2))) := by
    have l : Tendsto (fun z : ℝ => 1 / √(q c) * (2 * log (Y + √(2 * z + Y ^ 2)) - log 2)) (𝓝[>] 0)
        (𝓝 (1 / √(q c) * (2 * log (2 * Y) - log 2))) := by
      have : ContinuousAt (fun z : ℝ => 1 / √(q c) * (2 * log (Y + √(2 * z + Y ^ 2)) - log 2)) 0 := by
        have h : Y + √(2 * 0 + Y ^ 2) ≠ 0 := by positivity
        fun_prop (disch := assumption)
      have e : 1 / √(q c) * (2 * log (Y + √(2 * 0 + Y ^ 2)) - log 2) = 1 / √(q c) * (2 * log (2 * Y) - log 2) := by
        rw [mul_zero, zero_add, sqrt_sq Y0.le, two_mul Y]
      rw [← e]
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine (hc.add l).congr' ?_
    filter_upwards [near] with z h
    rw [integral_sub (ints z h.1 h.2.1 h.2.2 Y Y0.le le_rfl) ((P.plain_continuous h.1).intervalIntegrable _ _)]
    have e : ∫ y in (0 : ℝ)..Y, 2 / √(q c * (2 * z + y ^ 2)) = 1 / √(q c) * (2 * log (Y + √(2 * z + Y ^ 2)) - (log 2 + log z)) := by
      simp only [plain_term P]
      rw [intervalIntegral.integral_const_mul, plain_sum h.1, log_mul two_ne_zero h.1.ne']
    rw [e]
    unfold sweep
    ring
  -- The little that is left between that and where it ends goes away.
  have rest : Tendsto (fun z => sweep V (c - z) √(c - z - us) - sweep V (c - z) Y) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun z : ℝ => 2 / √(s * (Y / 2) ^ 2) * |√(c - z - us) - Y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((toY.sub_const Y).abs).const_mul (2 / √(s * (Y / 2) ^ 2))
    refine squeeze_zero_norm' ?_ b
    filter_upwards [near, toY.eventually (lt_mem_nhds (by linarith : Y / 2 < Y))] with z h hh
    have le : √(c - z - us) ≤ Y := sqrt_le_sqrt (by linarith [h.1])
    have e : sweep V (c - z) √(c - z - us) - sweep V (c - z) Y =
        ∫ y in Y..√(c - z - us), 2 * y / √(V (c - z) - V (c - z - y ^ 2)) :=
      integral_interval_sub_left (ints z h.1 h.2.1 h.2.2 _ (sqrt_nonneg _) le) (ints z h.1 h.2.1 h.2.2 _ Y0.le le_rfl)
    rw [e]
    refine norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_comm, uIoc_of_le le] at hy
    have y0 : 0 < y := by linarith [hy.1]
    have y2 : y ^ 2 ≤ c - us := by rw [← Y2]; exact pow_le_pow_left₀ y0.le hy.2 2
    have low := (far z y h.1 h.2.1 y0 (by linarith [h.2.2])).2
    have p : 0 < s * (Y / 2) ^ 2 := by positivity
    have more : s * (Y / 2) ^ 2 ≤ s * y ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hy.1]) 2) s0.le
    rw [sweep_term y0, norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left two_pos.le (sqrt_pos.mpr p) (sqrt_le_sqrt (more.trans low))
  refine ⟨_, (fixed.add rest).congr fun z => ?_⟩
  ring

/-- How far aside light passes that turns back at `m`. -/
noncomputable def aside (V : ℝ → ℝ) (m : ℝ) : ℝ := 1 / √(V m)

/-- The rings of any round hole. Light comes from `us` and goes to `ue`, turns back at `m k`, nearer and nearer to the top, and turns half a turn more
each time. Then each next one passes the edge of the dark `e ^ (-π √(q c))` times as far from it, in the limit. -/
theorem Peak.rings_of_any (top : 0 < V c) {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c)
    (h3 : ∀ k, m k < c) (hm : Tendsto m atTop (𝓝 c))
    (h4 : ∀ k : ℕ, sweep V (m k) √(m k - us) + sweep V (m k) √(m k - ue) = ψ + π * k) :
    Tendsto (fun k => (aside V (m (k + 1)) - aside V c) / (aside V (m k) - aside V c)) atTop (𝓝 (exp (-(π * √(q c))))) := by
  set z : ℕ → ℝ := fun k => c - m k with hz
  have z0 : ∀ k, 0 < z k := fun k => sub_pos.mpr (h3 k)
  have mz : ∀ k, m k = c - z k := fun k => by simp only [hz]; ring
  have zl : Tendsto z atTop (𝓝 0) := by simpa using hm.const_sub c
  have zw : Tendsto z atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨zl, Eventually.of_forall z0⟩
  have r0 : 0 < √(q c) := sqrt_pos.mpr P.at_edge
  obtain ⟨A, hA⟩ := P.leg_any hs hs1
  obtain ⟨B, hB⟩ := P.leg_any he he1
  have l := (hA.add hB).comp zw
  have D : Tendsto (fun k => log (z (k + 1)) - log (z k)) atTop (𝓝 (-(π * √(q c)) / 2)) := by
    have := (((l.comp (tendsto_add_atTop_nat 1)).sub l).sub_const π).mul_const (√(q c) / 2)
    rw [sub_self, zero_sub] at this
    refine (this.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
    have a := h4 k
    have b := h4 (k + 1)
    push_cast at b
    simp only [Function.comp_apply, ← mz]
    have e : ∀ x : ℝ, 1 / √(q c) * x * √(q c) = x := fun x => by field_simp
    linear_combination √(q c) / 2 * b - √(q c) / 2 * a + e (log (z (k + 1))) - e (log (z k))
  have R : Tendsto (fun k => (z (k + 1) / z k) ^ 2) atTop (𝓝 (exp (-(π * √(q c))))) := by
    have := ((continuous_exp.tendsto _).comp D).pow 2
    rw [← exp_natCast_mul] at this
    refine (this.congr fun k => ?_).trans (le_of_eq ?_)
    · simp only [Function.comp_apply]
      rw [exp_sub, exp_log (z0 _), exp_log (z0 _)]
    · congr 2; push_cast; ring
  have Vm : Tendsto (fun k => V (m k)) atTop (𝓝 (V c)) := (P.smooth.tendsto c).comp hm
  have pos : ∀ᶠ k in atTop, 0 < V (m k) := Vm.eventually (lt_mem_nhds top)
  have inside : ∀ᶠ k in atTop, m k ∈ Icc 0 c :=
    (hm.eventually (lt_mem_nhds P.c_pos)).mono fun k h => ⟨h.le, (h3 k).le⟩
  have qm : Tendsto (fun k => q (m k)) atTop (𝓝 (q c)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have b : Tendsto (fun k => L * |m k - c|) atTop (𝓝 0) := by simpa using ((hm.sub_const c).abs).const_mul L
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (inside.mono fun k h => ?_) b
    rw [Real.dist_eq]
    exact P.even _ h c ⟨P.c_pos.le, le_rfl⟩
  -- How far from the edge it passes, by `z`.
  let f : ℕ → ℝ := fun k => q (m k) / (√(V (m k)) * √(V c) * (√(V (m k)) + √(V c)))
  have t0 : 0 < √(V c) := sqrt_pos.mpr top
  have fl : Tendsto f atTop (𝓝 (q c / (√(V c) * √(V c) * (√(V c) + √(V c))))) := by
    have s := (continuous_sqrt.tendsto _).comp Vm
    exact qm.div ((s.mul_const _).mul (s.add_const _)) (by positivity)
  have f0 : q c / (√(V c) * √(V c) * (√(V c) + √(V c))) ≠ 0 := (div_pos P.at_edge (by positivity)).ne'
  have F : Tendsto (fun k => f (k + 1) / f k) atTop (𝓝 1) := by
    have := (fl.comp (tendsto_add_atTop_nat 1)).div fl f0
    rwa [div_self f0] at this
  have by_z : ∀ᶠ k in atTop, aside V (m k) - aside V c = z k ^ 2 * f k := by
    filter_upwards [pos] with k h
    have a0 : 0 < √(V (m k)) := sqrt_pos.mpr h
    have e : √(V c) ^ 2 - √(V (m k)) ^ 2 = z k ^ 2 * q (m k) := by rw [sq_sqrt top.le, sq_sqrt h.le]; exact P.shape (m k)
    simp only [f]
    unfold aside
    rw [← mul_div_assoc, ← e]
    field_simp
    ring
  have := R.mul F
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [by_z, (tendsto_add_atTop_nat 1).eventually by_z, pos, inside] with k a b h i
  have fk : f k ≠ 0 := (div_pos (P.pos _ i) (by have := sqrt_pos.mpr h; positivity)).ne'
  have := (z0 k).ne'
  rw [a, b]
  field_simp

end

/-- What bends light round a hole with a charge (Reissner, 1916, and Nordström, 1918), with `e` for the square of the charge: 0 for none, and 1/4 for the
most there is. -/
def pull (e u : ℝ) : ℝ := u ^ 2 - u ^ 3 + e * u ^ 4

/-- Light goes round where `2 - 3 c + 4 e c² = 0`, and that is a top. -/
theorem charged_peak {e c : ℝ} (he : 0 ≤ e) (c0 : 0 < c) (c1 : c ≤ 1) (h : 2 - 3 * c + 4 * e * c ^ 2 = 0) :
    Peak (pull e) (fun u => 3 * c - 1 - 6 * e * c ^ 2 + (1 - 4 * e * c) * (u - c) - e * (u - c) ^ 2) c (|1 - 4 * e * c| + 2 * e * c) where
  c_pos := c0
  smooth := by unfold pull; fun_prop
  shape u := by unfold pull; linear_combination (c * (c - u)) * h
  pos u hu := by
    have a : 0 ≤ (c - u) * ((2 - c) / 4) := mul_nonneg (by linarith [hu.2]) (by linarith)
    have b : 0 ≤ u * (2 - 3 / 2 * c) := mul_nonneg hu.1 (by linarith)
    have d : 0 ≤ e * u * (c - u) * c := mul_nonneg (mul_nonneg (mul_nonneg he hu.1) (by linarith [hu.2])) c0.le
    have i : c * (3 * c - 1 - 6 * e * c ^ 2 + (1 - 4 * e * c) * (u - c) - e * (u - c) ^ 2) =
        (c - u) * ((2 - c) / 4) + u * (2 - 3 / 2 * c) + e * u * (c - u) * c := by linear_combination (-(3 / 4) * c - 3 / 4 * u) * h
    have s : 0 < (c - u) * ((2 - c) / 4) + u * (2 - 3 / 2 * c) := by
      rcases hu.1.eq_or_lt with g | g
      · rw [← g]; have := mul_pos c0 (by linarith : 0 < (2 - c) / 4); linarith
      · have := mul_pos g (by linarith : 0 < 2 - 3 / 2 * c); linarith
    exact (mul_pos_iff_of_pos_left c0).mp (by rw [i]; linarith)
  even u hu v hv := by
    have i : (3 * c - 1 - 6 * e * c ^ 2 + (1 - 4 * e * c) * (u - c) - e * (u - c) ^ 2) -
        (3 * c - 1 - 6 * e * c ^ 2 + (1 - 4 * e * c) * (v - c) - e * (v - c) ^ 2) = ((1 - 4 * e * c) + e * (2 * c - u - v)) * (u - v) := by ring
    rw [i, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    have a : 0 ≤ e * (2 * c - u - v) := mul_nonneg he (by linarith [hu.2, hv.2])
    have b : 0 ≤ e * (u + v) := mul_nonneg he (by linarith [hu.1, hv.1])
    rw [abs_of_nonneg a]
    linarith

/-- The rings of a hole with a charge: each next one is `e ^ (-π √(2 - 3 c / 2))` times as thick, where light goes round at `1 / c` radii. -/
theorem charged {e c us ue ψ : ℝ} {m : ℕ → ℝ} (h0 : 0 ≤ e) (c0 : 0 < c) (c1 : c ≤ 1) (h : 2 - 3 * c + 4 * e * c ^ 2 = 0)
    (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c) (h3 : ∀ k, m k < c) (hm : Tendsto m atTop (𝓝 c))
    (h4 : ∀ k : ℕ, sweep (pull e) (m k) √(m k - us) + sweep (pull e) (m k) √(m k - ue) = ψ + π * k) :
    Tendsto (fun k => (aside (pull e) (m (k + 1)) - aside (pull e) c) / (aside (pull e) (m k) - aside (pull e) c)) atTop
      (𝓝 (exp (-(π * √(2 - 3 / 2 * c))))) := by
  have top : 0 < pull e c := by
    have i : pull e c = c ^ 2 * ((2 - c) / 4) := by unfold pull; linear_combination (c ^ 2 / 4) * h
    rw [i]
    exact mul_pos (by positivity) (by linarith)
  have := (charged_peak h0 c0 c1 h).rings_of_any top hs hs1 he he1 h3 hm h4
  have i : 3 * c - 1 - 6 * e * c ^ 2 + (1 - 4 * e * c) * (c - c) - e * (c - c) ^ 2 = 2 - 3 / 2 * c := by linear_combination (-(3 / 2)) * h
  simp only [i] at this
  exact this

/-- With as much charge as a hole can have light goes round at one radius of the horizon that it would have without, and each next ring is only
`e ^ (π / √2)`, 9.2 times, thinner. -/
theorem most_charged {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < 1) (he : 0 < ue) (he1 : ue < 1) (h3 : ∀ k, m k < 1)
    (hm : Tendsto m atTop (𝓝 1))
    (h4 : ∀ k : ℕ, sweep (pull (1 / 4)) (m k) √(m k - us) + sweep (pull (1 / 4)) (m k) √(m k - ue) = ψ + π * k) :
    Tendsto (fun k => (aside (pull (1 / 4)) (m (k + 1)) - aside (pull (1 / 4)) 1) / (aside (pull (1 / 4)) (m k) - aside (pull (1 / 4)) 1)) atTop
      (𝓝 (exp (-(π / √2)))) := by
  have := charged (by norm_num) one_pos le_rfl (by norm_num) hs hs1 he he1 h3 hm h4
  rwa [show (2 : ℝ) - 3 / 2 * 1 = 1 / 2 by norm_num, sqrt_div zero_le_one, sqrt_one, mul_one_div] at this

end BlackHole
