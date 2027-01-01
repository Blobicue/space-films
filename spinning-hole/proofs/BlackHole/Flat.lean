import BlackHole.Any

/-!
Where the hill is flat at its top. The rings of a hole with a charge thin out by the same part each time (`Any.lean`), and the more charge the slower.
Here is the end of that: with a little more charge than a hole can have, `e = 9/32`, the place where light goes round is about to be lost, and there
is no horizon any more. The hill falls off from its top as `(c - u)³ q u` (`Flat`), so light lingers there far longer. It has rings without end too,
but each next one is hardly thinner than the last (`hardly`): the `k`-th lies as `1 / k⁶` from the edge (`rings_flat`), and not as `e ^ (-π k)`. Whether
there is such a thing nobody knows.
-/

namespace BlackHole

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- A hill that is flat at `c`, and falls off from there as `(c - u)³ q u` all the way out to `u = 0`. -/
structure Flat (V q : ℝ → ℝ) (c L : ℝ) : Prop where
  c_pos : 0 < c
  smooth : Continuous V
  part_smooth : Continuous q
  shape : ∀ u, V c - V u = (c - u) ^ 3 * q u
  pos : ∀ u ∈ Icc 0 c, 0 < q u
  even : ∀ u ∈ Icc 0 c, ∀ v ∈ Icc 0 c, |q u - q v| ≤ L * |u - v|

/-- What is left of the way right at the top, if one looks at it so closely that it stays as large as it is. -/
noncomputable def lingers (t : ℝ) : ℝ := 2 * t / √((1 + t ^ 2) ^ 3 - 1)

/-- All of that. -/
noncomputable def linger : ℝ := ∫ t in Ioi (0 : ℝ), lingers t

theorem cube_big (t : ℝ) : 3 * t ^ 2 ≤ (1 + t ^ 2) ^ 3 - 1 := by
  have : 0 ≤ 3 * t ^ 4 + t ^ 6 := by positivity
  linarith [show (1 + t ^ 2) ^ 3 - 1 = 3 * t ^ 2 + (3 * t ^ 4 + t ^ 6) by ring]

theorem cube_pos {t : ℝ} (ht : 0 < t) : 0 < (1 + t ^ 2) ^ 3 - 1 := lt_of_lt_of_le (by positivity) (cube_big t)

theorem lingers_pos {t : ℝ} (ht : 0 < t) : 0 < lingers t := div_pos (by linarith) (sqrt_pos.mpr (cube_pos ht))

theorem lingers_le {t : ℝ} (ht : 0 < t) : lingers t ≤ 2 * (1 + t ^ 2)⁻¹ := by
  unfold lingers
  rw [← div_eq_mul_inv, div_le_div_iff₀ (sqrt_pos.mpr (cube_pos ht)) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) two_pos.le
  have : 0 ≤ 2 * t ^ 2 + t ^ 4 := by positivity
  linarith [show (1 + t ^ 2) ^ 3 - 1 - (t * (1 + t ^ 2)) ^ 2 = 2 * t ^ 2 + t ^ 4 by ring]

theorem lingers_measurable : Measurable lingers := by
  unfold lingers
  exact (by fun_prop : Continuous fun t : ℝ => 2 * t).measurable.div (by fun_prop : Continuous fun t : ℝ => √((1 + t ^ 2) ^ 3 - 1)).measurable

theorem lingers_sums : IntegrableOn lingers (Ioi 0) := by
  refine ((integrable_inv_one_add_sq.const_mul 2).integrableOn).mono' lingers_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [norm_eq_abs, abs_of_pos (lingers_pos ht)]
  exact lingers_le ht

theorem linger_pos : 0 < linger := by
  unfold linger
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun t ht => (lingers_pos ht).le)) lingers_sums]
  have : Ioi (0 : ℝ) ⊆ Function.support lingers ∩ Ioi 0 := fun t ht => ⟨(lingers_pos ht).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono this)
  rw [volume_Ioi]
  exact ENNReal.zero_lt_top

section
variable {V q : ℝ → ℝ} {c L : ℝ} (P : Flat V q c L)
include P

theorem Flat.at_edge : 0 < q c := P.pos c ⟨P.c_pos.le, le_rfl⟩

theorem Flat.least : ∃ k, 0 < k ∧ ∀ u ∈ Icc 0 c, k ≤ q u := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨c, P.c_pos.le, le_rfl⟩ P.part_smooth.continuousOn
  exact ⟨q u, P.pos u hu, fun v hv => hm hv⟩

theorem Flat.L_nonneg : 0 ≤ L := by
  have := P.even c ⟨P.c_pos.le, le_rfl⟩ 0 ⟨le_rfl, P.c_pos.le⟩
  rw [sub_zero, abs_of_pos P.c_pos] at this
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) P.c_pos

/-- The way as large as it stays. -/
theorem Flat.closely {z t : ℝ} (hz : 0 < z) : z * (2 * (√z * t) / √(V (c - z) - V (c - z - (√z * t) ^ 2))) =
    2 * t / √((1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z)) := by
  have r : 0 < √z := sqrt_pos.mpr hz
  have r2 : √z ^ 2 = z := sq_sqrt hz.le
  have e : V (c - z) - V (c - z - (√z * t) ^ 2) = (z * √z) ^ 2 * ((1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z)) := by
    have a := P.shape (c - z)
    have b := P.shape (c - z - z * t ^ 2)
    rw [mul_pow, mul_pow, r2]
    linear_combination b - a
  have p : 0 < z * √z := mul_pos hz r
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq p.le, show 2 * (√z * t) = √z * (2 * t) by ring, ← mul_div_assoc, ← mul_assoc,
    mul_div_mul_left _ _ p.ne']

theorem Flat.never_more : ∃ K z₁, 0 < z₁ ∧ 0 ≤ K ∧ ∀ z t, 0 < z → z ≤ z₁ → 0 < t → z + z * t ^ 2 ≤ c →
    |2 * t / √((1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z))| ≤ K * (1 + t ^ 2)⁻¹ := by
  obtain ⟨k, k0, hk⟩ := P.least
  have L0 := P.L_nonneg
  refine ⟨1 / √(k / 2) * 2, k / (L + 1), by positivity, by positivity, fun z t hz hz1 ht hc => ?_⟩
  have w0 : 0 < z * t ^ 2 := by positivity
  have u0 : c - z - z * t ^ 2 ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have m0 : c - z ∈ Icc 0 c := ⟨by linarith, by linarith⟩
  have Lz : L * z ≤ k := by
    rw [le_div_iff₀ (by linarith)] at hz1
    linarith
  have G := cube_big t
  have low : k / 2 * ((1 + t ^ 2) ^ 3 - 1) ≤ (1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z) := by
    have a := P.even _ m0 _ u0
    rw [show c - z - (c - z - z * t ^ 2) = z * t ^ 2 by ring, abs_of_pos w0] at a
    have b := (abs_le.mp a).2
    have d : L * (z * t ^ 2) ≤ k * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right Lz (sq_nonneg t)
      linarith
    have f : ((1 + t ^ 2) ^ 3 - 1) * k ≤ ((1 + t ^ 2) ^ 3 - 1) * q (c - z - z * t ^ 2) :=
      mul_le_mul_of_nonneg_left (hk _ u0) (cube_pos ht).le
    have g : k * (3 * t ^ 2) ≤ k * ((1 + t ^ 2) ^ 3 - 1) := mul_le_mul_of_nonneg_left G k0.le
    have h : 0 ≤ k * t ^ 2 := by positivity
    linarith
  have p : 0 < √(k / 2 * ((1 + t ^ 2) ^ 3 - 1)) := sqrt_pos.mpr (mul_pos (by positivity) (cube_pos ht))
  rw [abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_left (by linarith) p (sqrt_le_sqrt low)).trans ?_
  have e : 2 * t / √(k / 2 * ((1 + t ^ 2) ^ 3 - 1)) = 1 / √(k / 2) * lingers t := by
    unfold lingers
    rw [sqrt_mul (by positivity), div_mul_div_comm, one_mul]
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (lingers_le ht) (by positivity)

/-- One half of the way: the angle grows as 1 over the root of how near to the top the light turns back, and not as a logarithm. -/
theorem Flat.leg_flat {us : ℝ} (hs : 0 < us) (hs1 : us < c) :
    Tendsto (fun z => √z * sweep V (c - z) √(c - z - us)) (𝓝[>] 0) (𝓝 (linger / √(q c))) := by
  obtain ⟨K, z₁, z10, K0, far⟩ := P.never_more
  have near : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z ≤ z₁ ∧ z < c - us := by
    have a : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < min z₁ (c - us) := nhdsWithin_le_nhds (Iio_mem_nhds (lt_min z10 (by linarith)))
    filter_upwards [a, self_mem_nhdsWithin] with z h h0
    have b := lt_min_iff.mp h
    exact ⟨h0, b.1.le, b.2⟩
  let F : ℝ → ℝ → ℝ := fun z => (Ioc 0 (√(c - z - us) / √z)).indicator fun t => z * (2 * (√z * t) / √(V (c - z) - V (c - z - (√z * t) ^ 2)))
  have e : ∀ z, 0 < z → z < c - us → ∫ t in Ioi (0 : ℝ), F z t = √z * sweep V (c - z) √(c - z - us) := by
    intro z h0 h1
    have r : 0 < √z := sqrt_pos.mpr h0
    have b0 : 0 ≤ √(c - z - us) / √z := by positivity
    have s := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := √(c - z - us) / √z)
      (f := fun y => 2 * y / √(V (c - z) - V (c - z - y ^ 2))) √z
    rw [mul_zero, mul_div_cancel₀ _ r.ne'] at s
    unfold sweep
    rw [← s, ← mul_assoc, mul_self_sqrt h0.le, ← intervalIntegral.integral_const_mul, integral_of_le b0]
    simp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have goal : ∫ t in Ioi (0 : ℝ), 1 / √(q c) * lingers t = linger / √(q c) := by
    rw [MeasureTheory.integral_const_mul]
    unfold linger
    ring
  rw [← goal]
  refine Tendsto.congr' (near.mono fun z h => e z h.1 h.2.2) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => K * (1 + t ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul K).integrableOn ?_
  · refine Eventually.of_forall fun z => ?_
    have m : Measurable fun t : ℝ => 2 * (√z * t) / √(V (c - z) - V (c - z - (√z * t) ^ 2)) := by
      have := P.smooth
      exact (by fun_prop : Continuous fun t : ℝ => 2 * (√z * t)).measurable.div
        (by fun_prop : Continuous fun t : ℝ => √(V (c - z) - V (c - z - (√z * t) ^ 2))).measurable
    exact ((m.const_mul z).indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [near] with z h
    refine Eventually.of_forall fun t => ?_
    simp only [F]
    by_cases ht : t ∈ Ioc 0 (√(c - z - us) / √z)
    · rw [indicator_of_mem ht, P.closely h.1, norm_eq_abs]
      refine far z t h.1 h.2.1 ht.1 ?_
      have a : t * √z ≤ √(c - z - us) := (le_div_iff₀ (sqrt_pos.mpr h.1)).mp ht.2
      have b : (t * √z) ^ 2 ≤ √(c - z - us) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.1.le (sqrt_nonneg _)) a 2
      rw [mul_pow, sq_sqrt h.1.le, sq_sqrt (by linarith [h.2.2])] at b
      linarith
    · rw [indicator_of_notMem ht, norm_zero]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have t0 : 0 < t := ht
    have Q := P.part_smooth
    have d : 0 < (1 + t ^ 2) ^ 3 * q (c - 0 - 0 * t ^ 2) - q (c - 0) := by
      have := mul_pos (cube_pos t0) P.at_edge
      rw [zero_mul, sub_zero, sub_zero]
      linarith
    have l : Tendsto (fun z : ℝ => 2 * t / √((1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z))) (𝓝[>] 0) (𝓝 (1 / √(q c) * lingers t)) := by
      have k : ContinuousAt (fun z : ℝ => 2 * t / √((1 + t ^ 2) ^ 3 * q (c - z - z * t ^ 2) - q (c - z))) 0 :=
        continuousAt_const.div (by fun_prop) (sqrt_pos.mpr d).ne'
      have v : 2 * t / √((1 + t ^ 2) ^ 3 * q (c - 0 - 0 * t ^ 2) - q (c - 0)) = 1 / √(q c) * lingers t := by
        unfold lingers
        rw [zero_mul, sub_zero, sub_zero, show (1 + t ^ 2) ^ 3 * q c - q c = q c * ((1 + t ^ 2) ^ 3 - 1) by ring, sqrt_mul P.at_edge.le,
          div_mul_div_comm, one_mul]
      rw [← v]
      exact k.tendsto.mono_left nhdsWithin_le_nhds
    refine l.congr' ?_
    have wide : ∀ᶠ z in 𝓝[>] (0 : ℝ), t * √z < √(c - z - us) := by
      have a : ContinuousAt (fun z : ℝ => √(c - z - us) - t * √z) 0 := by fun_prop
      have b : 0 < √(c - 0 - us) - t * √0 := by
        rw [sqrt_zero, mul_zero, sub_zero, sub_zero]
        exact sqrt_pos.mpr (by linarith)
      have g := a.eventually (lt_mem_nhds b)
      filter_upwards [mem_nhdsWithin_of_mem_nhds g] with z h
      linarith
    filter_upwards [near, wide] with z h w
    have ht' : t ∈ Ioc 0 (√(c - z - us) / √z) := ⟨t0, (le_div_iff₀ (sqrt_pos.mpr h.1)).mpr w.le⟩
    simp only [F]
    rw [indicator_of_mem ht', P.closely h.1]

/-- The rings where the hill is flat: the `k`-th passes the edge of the dark as `1 / k⁶` times some length, in the limit. That they close in on the edge is
taken for granted. -/
theorem Flat.rings_flat (top : 0 < V c) {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c)
    (h3 : ∀ k, m k < c) (hm : Tendsto m atTop (𝓝 c))
    (h4 : ∀ k : ℕ, sweep V (m k) √(m k - us) + sweep V (m k) √(m k - ue) = ψ + π * k) :
    Tendsto (fun k : ℕ => (aside V (m k) - aside V c) * (k : ℝ) ^ 6) atTop
      (𝓝 ((2 * linger / (π * √(q c))) ^ 6 * (q c / (√(V c) * √(V c) * (√(V c) + √(V c)))))) := by
  set z : ℕ → ℝ := fun k => c - m k with hz
  have z0 : ∀ k, 0 < z k := fun k => sub_pos.mpr (h3 k)
  have mz : ∀ k, m k = c - z k := fun k => by simp only [hz]; ring
  have zl : Tendsto z atTop (𝓝 0) := by simpa using hm.const_sub c
  have zw : Tendsto z atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨zl, Eventually.of_forall z0⟩
  have l : Tendsto (fun k : ℕ => √(z k) * (ψ + π * k)) atTop (𝓝 (linger / √(q c) + linger / √(q c))) := by
    refine (((P.leg_flat hs hs1).add (P.leg_flat he he1)).comp zw).congr fun k => ?_
    simp only [Function.comp_apply, ← mz]
    rw [← h4 k]
    ring
  have by_k : Tendsto (fun k : ℕ => (ψ + π * k) / (k : ℝ)) atTop (𝓝 π) := by
    have a : Tendsto (fun k : ℕ => ψ / (k : ℝ) + π) atTop (𝓝 (0 + π)) := (tendsto_const_div_atTop_nhds_zero_nat ψ).add_const π
    rw [zero_add] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k h
    have : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  have root : Tendsto (fun k : ℕ => √(z k) * (k : ℝ)) atTop (𝓝 (2 * linger / (π * √(q c)))) := by
    have a := l.div by_k pi_pos.ne'
    have v : (linger / √(q c) + linger / √(q c)) / π = 2 * linger / (π * √(q c)) := by
      have := sqrt_pos.mpr P.at_edge
      field_simp
      ring
    rw [v] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0, by_k.eventually (lt_mem_nhds pi_pos)] with k h g
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    have n : ψ + π * k ≠ 0 := fun n => by rw [n, zero_div] at g; exact lt_irrefl _ g
    simp only [Pi.div_apply]
    field_simp
  have Vm : Tendsto (fun k => V (m k)) atTop (𝓝 (V c)) := (P.smooth.tendsto c).comp hm
  have pos : ∀ᶠ k in atTop, 0 < V (m k) := Vm.eventually (lt_mem_nhds top)
  have t0 : 0 < √(V c) := sqrt_pos.mpr top
  have fl : Tendsto (fun k => q (m k) / (√(V (m k)) * √(V c) * (√(V (m k)) + √(V c)))) atTop
      (𝓝 (q c / (√(V c) * √(V c) * (√(V c) + √(V c))))) := by
    have s := (continuous_sqrt.tendsto _).comp Vm
    exact ((P.part_smooth.tendsto c).comp hm).div ((s.mul_const _).mul (s.add_const _)) (by positivity)
  refine ((root.pow 6).mul fl).congr' ?_
  filter_upwards [pos] with k h
  have a0 : 0 < √(V (m k)) := sqrt_pos.mpr h
  have e : √(V c) ^ 2 - √(V (m k)) ^ 2 = z k ^ 3 * q (m k) := by rw [sq_sqrt top.le, sq_sqrt h.le]; exact P.shape (m k)
  have r : √(z k) ^ 6 = z k ^ 3 := by rw [show √(z k) ^ 6 = (√(z k) ^ 2) ^ 3 by ring, sq_sqrt (z0 k).le]
  have d : aside V (m k) - aside V c = (√(V c) ^ 2 - √(V (m k)) ^ 2) / (√(V (m k)) * √(V c) * (√(V (m k)) + √(V c))) := by
    unfold aside
    field_simp
    ring
  rw [mul_pow, r, d, e]
  ring

/-- So each next ring is hardly thinner than the last. -/
theorem Flat.hardly (top : 0 < V c) {us ue ψ : ℝ} {m : ℕ → ℝ} (hs : 0 < us) (hs1 : us < c) (he : 0 < ue) (he1 : ue < c)
    (h3 : ∀ k, m k < c) (hm : Tendsto m atTop (𝓝 c))
    (h4 : ∀ k : ℕ, sweep V (m k) √(m k - us) + sweep V (m k) √(m k - ue) = ψ + π * k) :
    Tendsto (fun k => (aside V (m (k + 1)) - aside V c) / (aside V (m k) - aside V c)) atTop (𝓝 1) := by
  have l := P.rings_flat top hs hs1 he he1 h3 hm h4
  have t0 : 0 < √(V c) := sqrt_pos.mpr top
  have r0 : 0 < √(q c) := sqrt_pos.mpr P.at_edge
  have n : (2 * linger / (π * √(q c))) ^ 6 * (q c / (√(V c) * √(V c) * (√(V c) + √(V c)))) ≠ 0 := by
    have := linger_pos
    have := P.at_edge
    have := pi_pos
    positivity
  have a := (l.comp (tendsto_add_atTop_nat 1)).div l n
  rw [div_self n] at a
  have b : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ 6) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 6
  have d := a.mul b
  rw [mul_one] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k h
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [div_pow, div_mul_div_comm, mul_assoc, mul_comm (((k : ℝ) + 1) ^ 6), ← mul_assoc, mul_assoc (aside V (m k) - aside V c), ← mul_assoc]
  rw [mul_div_mul_right _ _ (pow_ne_zero 6 k1), mul_div_mul_right _ _ (pow_ne_zero 6 k0)]

end

/-- With so much charge that light can only just go round: at 3/4 of a radius of the horizon that there would be without the charge. -/
theorem charged_flat : Flat (pull (9 / 32)) (fun u => 1 / 8 + 9 / 32 * u) (4 / 3) (9 / 32) where
  c_pos := by norm_num
  smooth := by unfold pull; fun_prop
  part_smooth := by fun_prop
  shape u := by unfold pull; ring
  pos u hu := by linarith [hu.1]
  even u _ v _ := by
    rw [show 1 / 8 + 9 / 32 * u - (1 / 8 + 9 / 32 * v) = 9 / 32 * (u - v) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 32)]

end BlackHole
