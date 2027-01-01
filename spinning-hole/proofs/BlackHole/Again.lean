import BlackHole.Light

/-!
Everything around the hole is seen again and again, without end. Light from one place to another may go round the hole first,
once or a thousand times: for any angle that is large enough there is a way of light that turns by just that angle on its way.
So whoever looks at the hole sees each thing behind, before and beside it, and themselves, infinitely often, each time
thinner and nearer to the edge of the dark: `without_end`.

That it is so is known (Darwin 1959; Hasse and Perlick 2002, also for holes that turn). Here it is proved from the equation for
light alone, `u'' = 3/2 u² - u`, where `u` is 1 over how far out the light is, by the angle around the hole.

A way that comes no nearer than to where `u` is `m` is written as `u = m - y²`, by which it turns round there without a stop: then
`y' = 1/2 sqrt (slope m y²)`, which is never 0.
-/

namespace BlackHole

open Real Set Filter Topology intervalIntegral

/-- How steeply `bend` falls off from `m` to `w` less than that. -/
noncomputable def slope (m w : ℝ) : ℝ := 2 * m - 3 * m ^ 2 - w + 3 * m * w - w ^ 2

theorem slope_is (m w : ℝ) : bend m - bend (m - w) = w * slope m w := by
  unfold bend slope; ring

theorem slope_pos {m w : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (hw : 0 ≤ w) (hm : w ≤ m) : 0 < slope m w := by
  have e : slope m w = m * (2 - 3 * m) + w * (3 * m - 1 - w) := by unfold slope; ring
  rw [e]
  have h2 : 0 < m * (2 - 3 * m) := by apply mul_pos h0; linarith
  rcases le_total 0 (3 * m - 1 - w) with h | h
  · have := mul_nonneg hw h; linarith
  · have h3 : m * (3 * m - 1 - w) ≤ w * (3 * m - 1 - w) := mul_le_mul_of_nonpos_right hm h
    have h4 : 0 < m * (1 - w) := by apply mul_pos h0; linarith
    nlinarith

theorem slope_le {m w : ℝ} (h1 : m < 2 / 3) (hw : 0 ≤ w) : slope m w ≤ 2 * (2 / 3 - m) + w := by
  have e : 2 * (2 / 3 - m) + w - slope m w = (2 / 3 - m) * (2 - 3 * m) + w * (2 - 3 * m) + w ^ 2 := by unfold slope; ring
  have : 0 ≤ 2 - 3 * m := by linarith
  have h2 : 0 ≤ (2 / 3 - m) * (2 - 3 * m) := mul_nonneg (by linarith) this
  have h3 := mul_nonneg hw this
  nlinarith [sq_nonneg w]

/-- How much angle a way needs for each bit of `y`. Further out than there is any out, it goes on as it was. -/
noncomputable def pays (m y : ℝ) : ℝ := 2 / √(slope m (min (y ^ 2) m))

theorem pays_slope {m : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (y : ℝ) : 0 < slope m (min (y ^ 2) m) :=
  slope_pos h0 h1 (le_min (sq_nonneg y) h0.le) (min_le_right _ _)

theorem pays_pos {m : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (y : ℝ) : 0 < pays m y :=
  div_pos two_pos (sqrt_pos.mpr (pays_slope h0 h1 y))

theorem pays_continuous {m : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) : Continuous (pays m) := by
  unfold pays
  refine continuous_const.div ?_ fun y => (sqrt_pos.mpr (pays_slope h0 h1 y)).ne'
  unfold slope
  fun_prop

theorem pays_ge {m : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (y : ℝ) : 1 ≤ pays m y := by
  have h := pays_slope h0 h1 y
  rw [pays, one_le_div (sqrt_pos.mpr h)]
  have h2 := slope_le h1 (le_min (sq_nonneg y) h0.le : 0 ≤ min (y ^ 2) m)
  have h3 := min_le_right (y ^ 2) m
  exact (sqrt_le_left (by norm_num)).mpr (by linarith)

/-- The angle from where the way is nearest to the hole. -/
noncomputable def swept (m y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, pays m s

section one
variable {m : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3)
include h0 h1

theorem swept_deriv (y : ℝ) : HasDerivAt (swept m) (pays m y) y :=
  integral_hasDerivAt_right ((pays_continuous h0 h1).intervalIntegrable _ _)
    ((pays_continuous h0 h1).stronglyMeasurableAtFilter _ _) (pays_continuous h0 h1).continuousAt

theorem swept_mono : StrictMono (swept m) :=
  strictMono_of_deriv_pos fun y => by rw [(swept_deriv h0 h1 y).deriv]; exact pays_pos h0 h1 y

theorem swept_ge {y : ℝ} (hy : 0 ≤ y) : y ≤ swept m y := by
  have h : ∫ _ in (0 : ℝ)..y, (1 : ℝ) ≤ swept m y :=
    integral_mono_on hy (by simp) ((pays_continuous h0 h1).intervalIntegrable _ _) fun s _ => pays_ge h0 h1 s
  simpa using h

omit h0 h1 in
theorem swept_neg (y : ℝ) : swept m (-y) = -swept m y := by
  have h : ∫ s in (0 : ℝ)..y, pays m (-s) = ∫ s in (-y)..(-0), pays m s := integral_comp_neg _
  have h2 : (fun s => pays m (-s)) = pays m := by funext s; simp [pays]
  rw [h2, neg_zero] at h
  have h3 : ∫ s in (0 : ℝ)..(-y), pays m s = -∫ s in (-y)..(0 : ℝ), pays m s := integral_symm _ _
  unfold swept
  linarith

theorem swept_onto : Function.Surjective (swept m) := by
  have hc : Continuous (swept m) := continuous_iff_continuousAt.mpr fun y => (swept_deriv h0 h1 y).continuousAt
  intro t
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-|t|, ?_⟩ ⟨|t|, ?_⟩
  · rw [swept_neg]; linarith [swept_ge h0 h1 (abs_nonneg t), neg_abs_le t]
  · linarith [swept_ge h0 h1 (abs_nonneg t), le_abs_self t]

end one

/-- A way of light from `us` to `ue` that turns by `A`, all of it outside of 1.5 radii. `v` is how fast `u` changes with the angle. -/
structure Way (us ue A : ℝ) (u v : ℝ → ℝ) : Prop where
  begins : u 0 = us
  arrives : u A = ue
  outside : ∀ t ∈ Icc 0 A, 0 < u t ∧ u t < 2 / 3
  goes : ∀ t ∈ Icc 0 A, HasDerivAt u (v t) t
  bends : ∀ t ∈ Icc 0 A, HasDerivAt v (3 / 2 * u t ^ 2 - u t) t

/-- How far around a way goes from `us` in to `m` and out again to `ue`. -/
noncomputable def around (us ue m : ℝ) : ℝ := swept m √(m - us) + swept m √(m - ue)

/-- To each nearest place there is a way, and it is seen where only light with that nearest place comes from. -/
theorem way_of {us ue m : ℝ} (hs : 0 < us) (he : 0 < ue) (h1 : m < 2 / 3) (hsm : us < m) (hem : ue < m) :
    ∃ u v, Way us ue (around us ue m) u v ∧ v (around us ue m) ^ 2 = bend m - bend ue ∧ v (around us ue m) < 0 := by
  have h0 : 0 < m := hs.trans hsm
  let e := (swept_mono h0 h1).orderIsoOfSurjective _ (swept_onto h0 h1)
  have e1 : ∀ t, swept m (e.symm t) = t := fun t => e.apply_symm_apply t
  have e2 : ∀ y, e.symm (swept m y) = y := fun y => e.symm_apply_apply y
  have de : ∀ t, HasDerivAt e.symm (pays m (e.symm t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (swept_deriv h0 h1 _) (pays_pos h0 h1 _).ne'
      (Eventually.of_forall e1)
  let y := fun t => e.symm (t - swept m √(m - us))
  have dy : ∀ t, HasDerivAt y (pays m (y t))⁻¹ t := fun t => by
    exact ((de (t - swept m √(m - us))).comp t ((hasDerivAt_id t).sub_const (swept m √(m - us)))).congr_deriv (mul_one _)
  have y0 : y 0 = -√(m - us) := by
    have : (0 : ℝ) - swept m √(m - us) = swept m (-√(m - us)) := by rw [swept_neg]; ring
    simp only [y, this, e2]
  have yA : y (around us ue m) = √(m - ue) := by
    have : around us ue m - swept m √(m - us) = swept m √(m - ue) := by unfold around; ring
    simp only [y, this, e2]
  have my : Monotone y := fun s t hst => e.symm.monotone (by linarith)
  have qs : √(m - us) ^ 2 = m - us := sq_sqrt (by linarith)
  have qe : √(m - ue) ^ 2 = m - ue := sq_sqrt (by linarith)
  have small : ∀ t ∈ Icc 0 (around us ue m), y t ^ 2 < m := fun t ht => by
    have a := my ht.1
    have b := my ht.2
    rw [y0] at a
    rw [yA] at b
    rcases le_total 0 (y t) with h | h
    · nlinarith [sqrt_nonneg (m - ue)]
    · nlinarith [sqrt_nonneg (m - us)]
  have pays_small : ∀ t, y t ^ 2 ≤ m → (pays m (y t))⁻¹ = √(slope m (y t ^ 2)) / 2 := fun t ht => by
    rw [pays, min_eq_left ht, inv_div]
  refine ⟨fun t => m - y t ^ 2, fun t => -(y t * √(slope m (y t ^ 2))), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [y0, neg_sq, qs]; ring
  · simp only [yA, qe]; ring
  · intro t ht
    have := small t ht
    constructor
    · linarith
    · nlinarith [sq_nonneg (y t)]
  · intro t ht
    refine (((dy t).pow 2).const_sub m).congr_deriv ?_
    rw [pays_small t (small t ht).le]
    push_cast
    ring
  · intro t ht
    have hy := small t ht
    have hp : 0 < slope m (y t ^ 2) := slope_pos h0 h1 (sq_nonneg _) hy.le
    have dw := (dy t).pow 2
    have ds : HasDerivAt (fun t => slope m (y t ^ 2)) ((-1 + 3 * m - 2 * y t ^ 2) * (2 * y t * (pays m (y t))⁻¹)) t := by
      have := (((dw.const_sub (2 * m - 3 * m ^ 2)).add (dw.const_mul (3 * m))).sub (dw.pow 2))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · simp only [Pi.pow_apply]; push_cast; ring
      · simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, slope]
    refine (((dy t).mul (ds.sqrt hp.ne')).neg).congr_deriv ?_
    rw [pays_small t hy.le]
    have hq : √(slope m (y t ^ 2)) ^ 2 = slope m (y t ^ 2) := sq_sqrt hp.le
    have hn : √(slope m (y t ^ 2)) ≠ 0 := (sqrt_pos.mpr hp).ne'
    have key : -(√(slope m (y t ^ 2)) / 2 * √(slope m (y t ^ 2))
        + y t * ((-1 + 3 * m - 2 * y t ^ 2) * (2 * y t * (√(slope m (y t ^ 2)) / 2)) / (2 * √(slope m (y t ^ 2)))))
        = -(√(slope m (y t ^ 2)) ^ 2 / 2 + y t ^ 2 * (-1 + 3 * m - 2 * y t ^ 2) / 2) := by
      field_simp
    rw [key, hq]
    unfold slope
    ring
  · have hp : 0 < slope m (m - ue) := slope_pos h0 h1 (by linarith) (by linarith)
    simp only [yA, qe, neg_sq, mul_pow, sq_sqrt hp.le]
    rw [← slope_is]
    ring_nf
  · have hp : 0 < slope m (m - ue) := slope_pos h0 h1 (by linarith) (by linarith)
    simp only [yA, qe]
    have := mul_pos (sqrt_pos.mpr (by linarith : 0 < m - ue)) (sqrt_pos.mpr hp)
    linarith

/-- The nearer to 1.5 radii light comes, the further it goes round, by how much nearer that is. -/
theorem swept_log {m Y : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (hY : 0 ≤ Y) :
    2 * log (1 + Y / √(2 * (2 / 3 - m))) ≤ swept m Y := by
  have d0 : 0 < √(2 * (2 / 3 - m)) := sqrt_pos.mpr (by linarith)
  have d2 : √(2 * (2 / 3 - m)) ^ 2 = 2 * (2 / 3 - m) := sq_sqrt (by linarith)
  generalize √(2 * (2 / 3 - m)) = d at d0 d2 ⊢
  have hI : ∀ s ∈ uIcc 0 Y, HasDerivAt (fun s => 2 * log (1 + s / d)) (2 / (d + s)) s := fun s hs => by
    rw [uIcc_of_le hY] at hs
    have : 0 < 1 + s / d := by have := div_nonneg hs.1 d0.le; linarith
    have a : HasDerivAt (fun s => 1 + s / d) (1 / d) s := ((hasDerivAt_id' s).div_const d).const_add 1
    refine ((a.log this.ne').const_mul 2).congr_deriv ?_
    have h3 : d + s ≠ 0 := by have := hs.1; positivity
    field_simp
  have hc : ContinuousOn (fun s => 2 / (d + s)) (uIcc 0 Y) := by
    have hd : ContinuousOn (fun s : ℝ => d + s) (uIcc 0 Y) := (continuous_const.add continuous_id).continuousOn
    have hn : ∀ s ∈ uIcc 0 Y, d + s ≠ 0 := by
      intro s hs
      rw [uIcc_of_le hY] at hs
      have := hs.1
      positivity
    exact ContinuousOn.div (f := fun _ : ℝ => (2 : ℝ)) continuousOn_const hd hn
  have h := integral_eq_sub_of_hasDerivAt hI hc.intervalIntegrable
  have h2 : ∫ s in (0 : ℝ)..Y, 2 / (d + s) ≤ swept m Y := by
    refine integral_mono_on hY hc.intervalIntegrable ((pays_continuous h0 h1).intervalIntegrable _ _) fun s hs => ?_
    have hp := pays_slope h0 h1 s
    refine div_le_div_of_nonneg_left zero_le_two (sqrt_pos.mpr hp) ?_
    rw [sqrt_le_left (by linarith [hs.1])]
    have a := slope_le h1 (le_min (sq_nonneg s) h0.le : 0 ≤ min (s ^ 2) m)
    have b := min_le_left (s ^ 2) m
    nlinarith [mul_nonneg d0.le hs.1]
  rw [h] at h2
  simpa using h2

theorem around_continuous {us ue lo hi : ℝ} (h0 : 0 < lo) (h1 : hi < 2 / 3) :
    Continuous fun m : Icc lo hi => around us ue m := by
  have hf : Continuous (Function.uncurry fun (m : Icc lo hi) (s : ℝ) => pays m s) := by
    unfold Function.uncurry pays
    refine continuous_const.div ?_ fun p =>
      (sqrt_pos.mpr (pays_slope (h0.trans_le p.1.2.1) (p.1.2.2.trans_lt h1) p.2)).ne'
    unfold slope
    fun_prop
  unfold around swept
  exact (continuous_parametric_intervalIntegral_of_continuous hf (by fun_prop)).add
    (continuous_parametric_intervalIntegral_of_continuous hf (by fun_prop))

/-- From one place to another, both further out than 1.5 radii, light goes round by any angle that is large enough. -/
theorem by_any_angle {us ue : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he1 : ue < 2 / 3) :
    ∃ A₀, ∀ A ≥ A₀, ∃ m, us < m ∧ ue < m ∧ m < 2 / 3 ∧ around us ue m = A := by
  obtain ⟨lo, hl, hl1⟩ := exists_between (max_lt hs1 he1)
  have hsl := (le_max_left us ue).trans_lt hl
  have hel := (le_max_right us ue).trans_lt hl
  have l0 : 0 < lo := hs.trans hsl
  refine ⟨around us ue lo, fun A hA => ?_⟩
  set Y := √(lo - us) with hY
  have Y0 : 0 < Y := sqrt_pos.mpr (by linarith)
  set z := (Y / exp (A / 2)) ^ 2 / 2 with hz
  have z0 : 0 < z := by positivity
  have hi1 : max lo (2 / 3 - z) < 2 / 3 := max_lt hl1 (by linarith)
  have far : A ≤ around us ue (max lo (2 / 3 - z)) := by
    set hi := max lo (2 / 3 - z) with hhi
    have hlo : lo ≤ hi := le_max_left _ _
    have h0 : 0 < hi := l0.trans_le hlo
    have a := swept_log h0 hi1 (sqrt_nonneg (hi - us))
    have b := (sqrt_nonneg (hi - ue)).trans (swept_ge h0 hi1 (sqrt_nonneg (hi - ue)))
    have d0 : 0 < √(2 * (2 / 3 - hi)) := sqrt_pos.mpr (by linarith)
    have d1 : √(2 * (2 / 3 - hi)) ≤ Y / exp (A / 2) := by
      rw [sqrt_le_left (by positivity)]
      have : 2 / 3 - z ≤ hi := le_max_right _ _
      linarith
    have c : exp (A / 2) ≤ 1 + √(hi - us) / √(2 * (2 / 3 - hi)) := by
      have c1 : Y ≤ √(hi - us) := sqrt_le_sqrt (by linarith)
      have c2 : exp (A / 2) ≤ √(hi - us) / √(2 * (2 / 3 - hi)) := by
        rw [le_div_iff₀ d0]
        have := (le_div_iff₀ (exp_pos (A / 2))).mp d1
        linarith
      linarith
    have := (le_log_iff_exp_le (by linarith [exp_pos (A / 2)])).mpr c
    unfold around
    linarith
  have hlh : lo ≤ max lo (2 / 3 - z) := le_max_left _ _
  have hc := around_continuous (us := us) (ue := ue) l0 hi1
  have : PreconnectedSpace (Icc lo (max lo (2 / 3 - z))) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨⟨lo, le_rfl, hlh⟩, hA⟩ ⟨⟨_, hlh, le_rfl⟩, far⟩
  exact ⟨m, hsl.trans_le m.2.1, hel.trans_le m.2.1, m.2.2.trans_lt hi1, hm⟩

theorem bend_inj {m n : ℝ} (h0 : 0 < m) (h1 : m < 2 / 3) (h2 : 0 < n) (h3 : n < 2 / 3) (h : bend m = bend n) : m = n := by
  have e : (m - n) * (m + n - (m ^ 2 + m * n + n ^ 2)) = 0 := by
    have : bend m - bend n = (m - n) * (m + n - (m ^ 2 + m * n + n ^ 2)) := by unfold bend; ring
    rw [← this, h, sub_self]
  have p : 0 < m + n - (m ^ 2 + m * n + n ^ 2) := by
    nlinarith [mul_pos h0 (by linarith : 0 < 2 / 3 - m), mul_pos h2 (by linarith : 0 < 2 / 3 - n), mul_pos h0 h2,
      mul_pos h0 (by linarith : 0 < 2 / 3 - n), mul_pos h2 (by linarith : 0 < 2 / 3 - m), sq_nonneg (m - n)]
  rcases mul_eq_zero.mp e with h4 | h4 <;> linarith

/-- Whoever is outside of 1.5 radii sees everything else that is there infinitely often, each time by light from another direction: `v` where
it arrives says from which. `ψ` is the angle between them as seen from the hole, and `k` how often light goes round on top of it. -/
theorem without_end {us ue : ℝ} (hs : 0 < us) (hs1 : us < 2 / 3) (he : 0 < ue) (he1 : ue < 2 / 3) (ψ : ℝ) :
    {w | ∃ k : ℕ, ∃ u v, Way us ue (ψ + 2 * π * k) u v ∧ v (ψ + 2 * π * k) = w}.Infinite := by
  obtain ⟨A₀, hA⟩ := by_any_angle hs hs1 he1
  obtain ⟨n, hn⟩ := exists_nat_ge ((A₀ - ψ) / (2 * π))
  have big : ∀ k : ℕ, ψ + 2 * π * ((n + k : ℕ) : ℝ) ≥ A₀ := fun k => by
    have p : 0 < 2 * π := by positivity
    have a := (div_le_iff₀ p).mp hn
    have b : 0 ≤ 2 * π * (k : ℝ) := by positivity
    push_cast
    nlinarith
  choose m m1 m2 m3 m4 using fun k => hA _ (big k)
  choose u v w1 w2 _ using fun k => way_of hs he (m3 k) (m1 k) (m2 k)
  simp only [m4] at w1 w2
  refine infinite_of_injective_forall_mem (f := fun k : ℕ => v k (ψ + 2 * π * ((n + k : ℕ) : ℝ))) ?_
    fun k => ⟨n + k, u k, v k, w1 k, rfl⟩
  intro j k hjk
  have a := w2 j
  have b := w2 k
  simp only at hjk
  rw [hjk, b] at a
  have c := bend_inj (hs.trans (m1 k)) (m3 k) (hs.trans (m1 j)) (m3 j) (by linarith)
  have d := m4 j
  rw [← c, m4 k] at d
  have p : (2 * π) ≠ 0 := by positivity
  have f : ((n + k : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) := mul_left_cancel₀ p (by linarith)
  have g : n + k = n + j := by exact_mod_cast f
  omega

end BlackHole
