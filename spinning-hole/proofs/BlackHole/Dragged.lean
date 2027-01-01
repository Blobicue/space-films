import BlackHole.Kerr
import BlackHole.Round

/-!
A hole that turns takes all that is near it round with it. Within a line outside of its horizon nothing can stand still, whatever engine it has
(`never_still`), and at the horizon all goes round at one and the same rate (`one_rate`). What is dropped with no push to the side is carried round too
(`dropped`), and told by the time of who is far away it goes round without end (`round_without_end`).

The faster it turns, the nearer its gas can circle (`nearer`), down to the horizon (`gas_at_most`), and the more of its weight it has given away as
light by then.

The last part is about how the dark of the fastest hole looks: one side of it is a straight line, along which light left from as good as the horizon
(`straight_side`), and who looks from too near above the axis does not see that line (`seen_from`).

All of it is known: Lense and Thirring (1918), Penrose (1969), Bardeen (1973), and Gralla, Lupsasca and Strominger (2017) for the straight line.
-/

namespace BlackHole.Dragged

open Real Set Filter Topology BlackHole.Kerr BlackHole.Round

variable {M a r θ : ℝ}

/-- How long a step is, by the metric: less than 0 for what goes slower than light, and 0 for light. -/
noncomputable def long (M a r θ : ℝ) (v : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, metric M a r θ i j * v i * v j

/-- The part of the metric that says how wide it is round the axis, `W`, and what is of time and of that together, `-T`, both `S` times. -/
noncomputable def W (M a r θ : ℝ) : ℝ := (r ^ 2 + a ^ 2) ^ 2 - D M a r * a ^ 2 * sin θ ^ 2

theorem W_eq : W M a r θ = (r ^ 2 + a ^ 2) * S a r θ + 2 * M * a ^ 2 * r * sin θ ^ 2 := by
  unfold W S D
  rw [cos_sq']
  ring

theorem W_pos (hM : 0 < M) (hr : 0 < r) : 0 < W M a r θ := by
  rw [W_eq]
  unfold S
  positivity

theorem long_eq (hr : 0 < r) (hD : D M a r ≠ 0) (v : Fin 4 → ℝ) : S a r θ * long M a r θ v =
    -(S a r θ - 2 * M * r) * v 0 ^ 2 - 4 * M * a * r * sin θ ^ 2 * v 0 * v 3 + W M a r θ * sin θ ^ 2 * v 3 ^ 2
      + S a r θ ^ 2 * (v 1 ^ 2 / D M a r + v 2 ^ 2) := by
  have hS : S a r θ ≠ 0 := by unfold S; positivity
  rw [W_eq]
  simp [long, metric, Fin.sum_univ_four]
  field_simp
  ring

/-- Within that line, where `r² + a² cos² θ < 2 M r`, all that is not faster than light goes round the way the hole turns. -/
theorem never_still (hM : 0 < M) (ha : 0 < a) (hr : 0 < r) (hs : sin θ ≠ 0) (outside : 0 < D M a r) (within : S a r θ < 2 * M * r)
    {v : Fin 4 → ℝ} (on : 0 < v 0) (slower : long M a r θ v ≤ 0) : 0 < v 3 := by
  have hS : 0 < S a r θ := by unfold S; positivity
  have e := long_eq (M := M) (θ := θ) hr outside.ne' v
  have h1 : S a r θ * long M a r θ v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le slower
  have h2 : 0 < -(S a r θ - 2 * M * r) * v 0 ^ 2 := mul_pos (by linarith) (by positivity)
  have h3 : 0 ≤ W M a r θ * sin θ ^ 2 * v 3 ^ 2 := by have := (W_pos (a := a) (θ := θ) hM hr).le; positivity
  have h4 : 0 ≤ S a r θ ^ 2 * (v 1 ^ 2 / D M a r + v 2 ^ 2) := by positivity
  have h5 : 0 < 4 * M * a * r * sin θ ^ 2 * v 0 * v 3 := by linarith
  have h6 : 0 < 4 * M * a * r * sin θ ^ 2 * v 0 := by positivity
  exact (mul_pos_iff_of_pos_left h6).mp h5

/-- How fast space itself goes round there, as an angle for each unit of the time far away. -/
noncomputable def drag (M a r θ : ℝ) : ℝ := 2 * M * a * r / W M a r θ

/-- Nothing goes round faster or slower than that by more than a part which is gone at the horizon, where `D` is 0. -/
theorem carried (hM : 0 < M) (hr : 0 < r) (hs : sin θ ≠ 0) (outside : 0 < D M a r) {v : Fin 4 → ℝ} (slower : long M a r θ v ≤ 0) :
    (sin θ * (v 3 - drag M a r θ * v 0)) ^ 2 ≤ D M a r * (S a r θ / W M a r θ) ^ 2 * v 0 ^ 2 := by
  have hS : 0 < S a r θ := by unfold S; positivity
  have hW := W_pos (a := a) (θ := θ) hM hr
  have e := long_eq (M := M) (θ := θ) hr outside.ne' v
  have h1 : S a r θ * long M a r θ v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le slower
  have h4 : 0 ≤ S a r θ ^ 2 * (v 1 ^ 2 / D M a r + v 2 ^ 2) := by positivity
  have h5 : -(S a r θ - 2 * M * r) * v 0 ^ 2 - 4 * M * a * r * sin θ ^ 2 * v 0 * v 3 + W M a r θ * sin θ ^ 2 * v 3 ^ 2 ≤ 0 := by linarith
  -- What is left over of the square is just `D`.
  have key : (S a r θ - 2 * M * r) * W M a r θ + (2 * M * a * r) ^ 2 * sin θ ^ 2 = D M a r * S a r θ ^ 2 := by
    unfold W S D
    rw [cos_sq']
    ring
  have h6 : (sin θ * (W M a r θ * v 3 - 2 * M * a * r * v 0)) ^ 2 ≤ D M a r * S a r θ ^ 2 * v 0 ^ 2 := by
    have := mul_nonpos_of_nonneg_of_nonpos hW.le h5
    rw [← key]
    nlinarith [this]
  have h7 : sin θ * (v 3 - drag M a r θ * v 0) = sin θ * (W M a r θ * v 3 - 2 * M * a * r * v 0) / W M a r θ := by
    unfold drag
    field_simp
  rw [h7, div_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h6
    _ = _ := by field_simp

/-- At the horizon that is one rate, the same from pole to pole: the hole turns like one solid thing. -/
theorem one_rate (hr : 0 < r) (horizon : D M a r = 0) : drag M a r θ = a / (r ^ 2 + a ^ 2) := by
  have h : 2 * M * r = r ^ 2 + a ^ 2 := by unfold D at horizon; linarith
  have : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold drag W
  rw [horizon, show 2 * M * a * r = a * (2 * M * r) by ring, h]
  field_simp
  ring

/-- What has no turning of its own, as what is dropped from far away or let go by who only hovers, goes round just as fast as space does. -/
theorem dropped (hM : 0 < M) (hr : 0 < r) (hD : D M a r ≠ 0) {p : Fin 4 → ℝ} (no_turning : p 3 = 0) :
    ∑ j, inverse M a r θ 3 j * p j = drag M a r θ * ∑ j, inverse M a r θ 0 j * p j := by
  have hS : S a r θ ≠ 0 := by unfold S; positivity
  have hW := (W_pos (a := a) (θ := θ) hM hr).ne'
  have e : (r ^ 2 + a ^ 2) ^ 2 - D M a r * a ^ 2 * sin θ ^ 2 = W M a r θ := rfl
  simp [inverse, Fin.sum_univ_four, no_turning, drag, e]
  field_simp

/-- By the time `t` of who is far away it never comes to the horizon, at `h`, and as long as it is seen it goes round: more often than any number. -/
theorem round_without_end {h R : ℝ} (hM : 0 < M) (ha : 0 < a) (hh : 0 < h) (outer : 0 ≤ D M a h ∧ M ≤ h) {r θ φ : ℝ → ℝ}
    (outside : ∀ t, h < r t ∧ r t ≤ R) (goes : ∀ t, HasDerivAt φ (drag M a (r t) (θ t)) t) : Tendsto φ atTop atTop := by
  set c := 2 * M * a * h / (R ^ 2 + a ^ 2) ^ 2 with hc
  have c0 : 0 < c := by positivity
  have least : ∀ t, c ≤ drag M a (r t) (θ t) := fun t => by
    obtain ⟨h1, h2⟩ := outside t
    have r0 : 0 < r t := hh.trans h1
    have hD : 0 ≤ D M a (r t) := by
      have := outer.1
      unfold D at *
      nlinarith [outer.2]
    have hW := W_pos (a := a) (θ := θ t) hM r0
    have most : W M a (r t) (θ t) ≤ (R ^ 2 + a ^ 2) ^ 2 := by
      have k : 0 ≤ D M a (r t) * a ^ 2 * sin (θ t) ^ 2 := by positivity
      have k2 : (r t ^ 2 + a ^ 2) ^ 2 ≤ (R ^ 2 + a ^ 2) ^ 2 := by gcongr
      unfold W
      linarith
    unfold drag
    rw [hc]
    gcongr
  have grows : ∀ t, 0 ≤ t → φ 0 + c * t ≤ φ t := fun t ht => by
    have d : ∀ t, HasDerivAt (fun t => φ t - c * t) (drag M a (r t) (θ t) - c * 1) t := fun t => (goes t).sub ((hasDerivAt_id' t).const_mul c)
    have m : Monotone fun t => φ t - c * t :=
      monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by rw [(d t).deriv]; linarith [least t]
    have := m ht
    simp only at this
    linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (φ 0) (tendsto_id.const_mul_atTop c0))
  filter_upwards [eventually_ge_atTop 0] with t ht using grows t ht

/-- Round the fastest hole there is, the places where light goes round come down to the horizon, at `M`, with one turning and up to one of Carter's numbers. -/
theorem to_the_horizon (hM : 0 < M) : Tendsto (turnsAt M M) (𝓝[>] M) (𝓝 (2 * M)) ∧ Tendsto (carterAt M M) (𝓝[>] M) (𝓝 (3 * M ^ 2)) := by
  constructor
  · have c : Continuous fun r : ℝ => (r ^ 2 + M ^ 2 - 2 * r * (r - M)) / M := by fun_prop
    have t := (c.tendsto M).mono_left (nhdsWithin_le_nhds (s := Ioi M))
    have v : (M ^ 2 + M ^ 2 - 2 * M * (M - M)) / M = 2 * M := by field_simp; ring
    rw [v] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : r - M ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
    unfold turnsAt
    field_simp
    ring
  · have c : Continuous fun r : ℝ => r ^ 3 * (4 * M - r) / M ^ 2 := by fun_prop
    have t := (c.tendsto M).mono_left (nhdsWithin_le_nhds (s := Ioi M))
    have v : M ^ 3 * (4 * M - M) / M ^ 2 = 3 * M ^ 2 := by field_simp; ring
    rw [v] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : r - M ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
    unfold carterAt
    field_simp
    ring

/-- All light with that turning, `2 M`, and no more than that of Carter's number comes from far away down to the horizon without ever turning back,
and is not pushed there any more, to first and to second order: it just comes to rest. All of these lie on one line in the picture. -/
theorem straight_side {q : ℝ} (hM : 0 < M) (hq : q ≤ 3 * M ^ 2) :
    push M M (2 * M) q M = 0 ∧ push' M M (2 * M) q M = 0 ∧ ∀ r, M < r → 0 < push M M (2 * M) q r := by
  have e : ∀ r, push M M (2 * M) q r = (r - M) ^ 2 * ((r + M) ^ 2 - M ^ 2 - q) := fun r => by unfold push; ring
  refine ⟨by rw [e]; ring, by unfold push'; ring, fun r hr => ?_⟩
  rw [e]
  have : 0 < r - M := sub_pos.mpr hr
  have : 0 < (r + M) ^ 2 - M ^ 2 - q := by nlinarith
  positivity

/-- Whether an eye far away, at an angle `i` from the axis, sees light with that turning and Carter's number `q`: that is so if this is not less than 0, and
then it is the square of how high above the middle of the picture it is seen. -/
noncomputable def high (M q i : ℝ) : ℝ := q + cos i ^ 2 * (M ^ 2 - (2 * M) ^ 2 / sin i ^ 2)

/-- The straight side is seen by who looks from further off the axis than the angle whose sine is `√3 - 1`, some 47 degrees, and by nobody else. -/
theorem seen_from {i : ℝ} (hM : 0 < M) (hi : 0 < sin i) : (∃ q ≤ 3 * M ^ 2, 0 ≤ high M q i) ↔ √3 - 1 ≤ sin i := by
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have b3 : 1 < √3 := by nlinarith [sqrt_nonneg 3]
  have c3 : √3 < 2 := by nlinarith [sqrt_nonneg 3]
  have le1 := sin_le_one i
  have e : high M (3 * M ^ 2) i * sin i ^ 2 = -M ^ 2 * ((sin i ^ 2 - 4) ^ 2 - 12) := by
    unfold high
    rw [cos_sq']
    field_simp
    ring
  have f : (sin i ^ 2 - 4) ^ 2 - 12 = (sin i ^ 2 - 4 - 2 * √3) * ((sin i - (√3 - 1)) * (sin i + (√3 - 1))) := by
    linear_combination (4 + (sin i ^ 2 - 4 - 2 * √3)) * s3
  have neg : sin i ^ 2 - 4 - 2 * √3 < 0 := by nlinarith
  have pos : 0 < sin i + (√3 - 1) := by linarith
  have iff : 0 ≤ high M (3 * M ^ 2) i ↔ √3 - 1 ≤ sin i := by
    have h2 : 0 < sin i ^ 2 := by positivity
    rw [← mul_nonneg_iff_of_pos_right h2, e, f]
    have m2 : 0 < M ^ 2 := by positivity
    constructor
    · intro h
      by_contra n
      have n' : sin i - (√3 - 1) < 0 := by linarith [not_le.mp n]
      have : 0 < (sin i ^ 2 - 4 - 2 * √3) * ((sin i - (√3 - 1)) * (sin i + (√3 - 1))) :=
        mul_pos_of_neg_of_neg neg (mul_neg_of_neg_of_pos n' pos)
      nlinarith [mul_pos m2 this]
    · intro h
      have : (sin i ^ 2 - 4 - 2 * √3) * ((sin i - (√3 - 1)) * (sin i + (√3 - 1))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg neg.le (mul_nonneg (by linarith) pos.le)
      nlinarith [mul_nonneg m2.le (neg_nonneg.mpr this)]
  rw [← iff]
  constructor
  · rintro ⟨q, hq, h⟩
    unfold high at *
    linarith
  · exact fun h => ⟨_, le_rfl, h⟩

/-! The gas. Here `s` is how much the hole turns as a part of the most there is, and `x` the root of how many times `M` something is out. What goes round there
in the plane has the energy `√(kept s x)` for each part of its weight (Bardeen, Press and Teukolsky, 1972; taken from there). -/

/-- The square of the energy that is left to what goes round there. -/
noncomputable def kept (s x : ℝ) : ℝ := (x ^ 3 - 2 * x + s) ^ 2 / (x ^ 3 * (x ^ 3 - 3 * x + 2 * s))

/-- Where this is more than 0, gas loses energy as it sinks, so it can go on round nearer in. Where it is less there is no more to lose, and it falls. -/
noncomputable def sinks (s x : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 + 8 * s * x - 3 * s ^ 2

theorem kept_deriv {s x : ℝ} (hx : 0 < x) (round : 0 < x ^ 3 - 3 * x + 2 * s) :
    HasDerivAt (kept s) (2 * x ^ 2 * (x ^ 3 - 2 * x + s) * sinks s x / (x ^ 3 * (x ^ 3 - 3 * x + 2 * s)) ^ 2) x := by
  have i := hasDerivAt_id' x
  have c : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have p : HasDerivAt (fun x : ℝ => (x ^ 3 - 2 * x + s) ^ 2) (2 * (x ^ 3 - 2 * x + s) * (3 * x ^ 2 - 2)) x := by
    have h : HasDerivAt (fun x : ℝ => x ^ 3 - 2 * x + s) (3 * x ^ 2 - 2 * 1) x := (c.sub (i.const_mul 2)).add_const s
    exact (h.pow 2).congr_deriv (by push_cast; ring)
  have q : HasDerivAt (fun x : ℝ => x ^ 3 * (x ^ 3 - 3 * x + 2 * s)) (3 * x ^ 2 * (x ^ 3 - 3 * x + 2 * s) + x ^ 3 * (3 * x ^ 2 - 3)) x := by
    have h : HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x + 2 * s) (3 * x ^ 2 - 3 * 1) x := (c.sub (i.const_mul 3)).add_const (2 * s)
    exact (c.mul h).congr_deriv (by ring)
  have n : x ^ 3 * (x ^ 3 - 3 * x + 2 * s) ≠ 0 := by positivity
  refine (p.div q n).congr_deriv ?_
  congr 1
  unfold sinks
  ring

/-- How much a hole turns whose gas goes round down to `x` and no further. -/
noncomputable def turnsFor (x : ℝ) : ℝ := x * (4 - √(3 * x ^ 2 - 2)) / 3

/-- The last orbit that lasts is where `turnsFor x = s`: further out gas can still sink from one to the next, and nearer in it cannot. -/
theorem last_orbit {s x : ℝ} (hs : s ≤ 1) (hx : 1 ≤ x) : 0 < sinks s x ↔ turnsFor x < s := by
  have w2 : √(3 * x ^ 2 - 2) ^ 2 = 3 * x ^ 2 - 2 := sq_sqrt (by nlinarith)
  have w0 := sqrt_nonneg (3 * x ^ 2 - 2)
  have e : sinks s x = 3 * ((s - turnsFor x) * (x * (4 + √(3 * x ^ 2 - 2)) / 3 - s)) := by
    unfold sinks turnsFor
    linear_combination (-(x ^ 2) / 3) * w2
  have far : 0 < x * (4 + √(3 * x ^ 2 - 2)) / 3 - s := by nlinarith [mul_nonneg (by linarith : 0 ≤ x) w0]
  rw [e, mul_pos_iff_of_pos_left (by norm_num), mul_pos_iff_of_pos_right far, sub_pos]

/-- The faster the hole turns, the nearer in that is. -/
theorem nearer : StrictAntiOn turnsFor (Ici 1) := by
  have inside : ∀ x : ℝ, 1 ≤ x → 0 < 3 * x ^ 2 - 2 := fun x hx => by nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by unfold turnsFor; fun_prop) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx1 : 1 < x := hx
  have p := inside x hx1.le
  have w2 : √(3 * x ^ 2 - 2) ^ 2 = 3 * x ^ 2 - 2 := sq_sqrt p.le
  have w1 : 1 < √(3 * x ^ 2 - 2) := by rw [lt_sqrt (by norm_num)]; nlinarith
  have i := hasDerivAt_id' x
  have sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have r := ((sq.const_mul 3).sub_const 2).sqrt p.ne'
  have d : HasDerivAt turnsFor (-2 * (√(3 * x ^ 2 - 2) - 1) ^ 2 / (3 * √(3 * x ^ 2 - 2))) x := by
    refine ((i.mul (r.const_sub 4)).div_const 3).congr_deriv ?_
    have : √(3 * x ^ 2 - 2) ≠ 0 := by positivity
    field_simp
    linear_combination w2
  rw [d.deriv]
  have : 0 < (√(3 * x ^ 2 - 2) - 1) ^ 2 := by have := sub_pos.mpr w1; positivity
  apply div_neg_of_neg_of_pos <;> [linarith; positivity]

/-- From `6 M` without turning to `M`, where the horizon of the fastest is. There gas has given away all but `1 / √3` of its weight: 42 of 100 parts. -/
theorem gas_at_most : turnsFor (√6) = 0 ∧ turnsFor 1 = 1 ∧ Tendsto (kept 1) (𝓝[>] 1) (𝓝 (1 / 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold turnsFor
    rw [sq_sqrt (by norm_num), show (3 * 6 - 2 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  · unfold turnsFor
    norm_num
  · have c : ContinuousAt (fun x : ℝ => (x ^ 2 + x - 1) ^ 2 / (x ^ 3 * (x + 2))) 1 := by
      have c1 : Continuous fun x : ℝ => (x ^ 2 + x - 1) ^ 2 := by fun_prop
      have c2 : Continuous fun x : ℝ => x ^ 3 * (x + 2) := by fun_prop
      exact c1.continuousAt.div c2.continuousAt (by norm_num)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    rw [show ((1 : ℝ) ^ 2 + 1 - 1) ^ 2 / (1 ^ 3 * (1 + 2)) = 1 / 3 by norm_num] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have h0 : x - 1 ≠ 0 := (sub_pos.mpr hx1).ne'
    have x0 : x ≠ 0 := by positivity
    have x2 : x + 2 ≠ 0 := by positivity
    have e : x ^ 3 - 3 * x + 2 * 1 = (x - 1) ^ 2 * (x + 2) := by ring
    unfold kept
    rw [e]
    field_simp
    ring

end BlackHole.Dragged
