import BlackHole.Falling

/-!
How long one has who is inside of the horizon. However one moves there, with whatever engine and in whatever direction, it is less than
`π / 2` times what light needs for one radius by one's own watch (`time_left`), and no less will do: who lets go near the horizon and
only falls has as much of that as one likes (`best`). So every way to struggle only makes it shorter.

A way is told by any number `x` that grows along it: how far out one is, `r`, two angles, and `t`, which is the time of
those far away outside of the horizon and is a direction like any other inside. Its own time `s` runs as the metric says, `watch`.
-/

namespace BlackHole

open Real Set

/-- How fast the watch of one runs who moves so, squared, by the metric of Schwarzschild. Inside of the horizon `1/r - 1` is more than 0. -/
noncomputable def watch (r r' t' θ θ' φ' : ℝ) : ℝ := r' ^ 2 / (1 / r - 1) - (1 / r - 1) * t' ^ 2 - r ^ 2 * (θ' ^ 2 + sin θ ^ 2 * φ' ^ 2)

/-- It is the metric outside as well. -/
theorem watch_is (r r' t' θ θ' φ' : ℝ) :
    watch r r' t' θ θ' φ' = slow r * t' ^ 2 - r' ^ 2 / slow r - r ^ 2 * (θ' ^ 2 + sin θ ^ 2 * φ' ^ 2) := by
  have h : 1 / r - 1 = -slow r := by unfold slow; ring
  unfold watch
  rw [h, div_neg]
  ring

/-- What is left from `r` to the middle, for one who only falls. -/
noncomputable def left (r : ℝ) : ℝ := arcsin (√r) - √r * √(1 - r)

theorem left_zero : left 0 = 0 := by simp [left]

theorem left_one : left 1 = π / 2 := by simp [left]

theorem left_continuous : Continuous left := by unfold left; fun_prop

theorem left_deriv {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : HasDerivAt left (1 / √(1 / r - 1)) r := by
  have a : 0 < √r := sqrt_pos.mpr h0
  have b : 0 < √(1 - r) := sqrt_pos.mpr (by linarith)
  have a2 : √r ^ 2 = r := sq_sqrt h0.le
  have b2 : √(1 - r) ^ 2 = 1 - r := sq_sqrt (by linarith)
  have ds : HasDerivAt (fun r : ℝ => √r) (1 / (2 * √r)) r := hasDerivAt_sqrt h0.ne'
  have dc : HasDerivAt (fun r : ℝ => √(1 - r)) (-1 / (2 * √(1 - r))) r :=
    ((hasDerivAt_id' r).const_sub 1).sqrt (by linarith)
  have da : HasDerivAt (fun r : ℝ => arcsin (√r)) (1 / √(1 - √r ^ 2) * (1 / (2 * √r))) r :=
    (hasDerivAt_arcsin (by linarith) (by nlinarith)).comp r ds
  have e : √(1 / r - 1) = √(1 - r) / √r := by
    rw [← sqrt_div (by linarith)]
    congr 1
    field_simp
  refine (da.sub (ds.mul dc)).congr_deriv ?_
  rw [e, a2]
  field_simp
  rw [a2, b2]
  ring

/-- However one moves, the watch runs no faster than what is left runs out. -/
theorem watch_le {r r' t' θ θ' φ' s' : ℝ} (h0 : 0 < r) (h1 : r < 1) (hr : r' ≤ 0) (h : s' ^ 2 = watch r r' t' θ θ' φ') :
    s' ≤ -(1 / √(1 / r - 1) * r') := by
  have p : 0 < 1 / r - 1 := sub_pos.mpr ((one_lt_div h0).mpr h1)
  have a : s' ^ 2 ≤ (-(1 / √(1 / r - 1) * r')) ^ 2 := by
    have : (-(1 / √(1 / r - 1) * r')) ^ 2 = r' ^ 2 / (1 / r - 1) := by
      rw [neg_sq, mul_pow, div_pow, sq_sqrt p.le]
      ring
    rw [this, h]
    unfold watch
    have := mul_nonneg p.le (sq_nonneg t')
    have : 0 ≤ r ^ 2 * (θ' ^ 2 + sin θ ^ 2 * φ' ^ 2) := by positivity
    linarith
  exact abs_le_of_sq_le_sq' a (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)) |>.2

/-- One who is inside, from `a` to `b` of the way: less time goes by than was left at first, less what is left then. -/
theorem time_spent {r t θ φ s r' t' θ' φ' s' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (inside : ∀ x ∈ Icc a b, 0 < r x ∧ r x < 1) (inward : ∀ x ∈ Icc a b, r' x ≤ 0)
    (hr : ∀ x ∈ Icc a b, HasDerivAt r (r' x) x) (_ht : ∀ x ∈ Icc a b, HasDerivAt t (t' x) x)
    (_hθ : ∀ x ∈ Icc a b, HasDerivAt θ (θ' x) x) (_hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt s (s' x) x)
    (h : ∀ x ∈ Icc a b, s' x ^ 2 = watch (r x) (r' x) (t' x) (θ x) (θ' x) (φ' x)) :
    s b - s a ≤ left (r a) - left (r b) := by
  have d : ∀ x ∈ Icc a b, HasDerivAt (fun x => s x + left (r x)) (s' x + 1 / √(1 / r x - 1) * r' x) x := fun x hx =>
    (hs x hx).add ((left_deriv (inside x hx).1 (inside x hx).2).comp x (hr x hx))
  have m : AntitoneOn (fun x => s x + left (r x)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    rw [(d x hx).deriv]
    linarith [watch_le (inside x hx).1 (inside x hx).2 (inward x hx) (h x hx)]
  have := m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at this
  linarith

theorem left_grows : StrictMonoOn left (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) left_continuous.continuousOn fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(left_deriv hr.1 hr.2).deriv]
  have : 0 < 1 / r - 1 := sub_pos.mpr ((one_lt_div hr.1).mpr hr.2)
  positivity

/-- Whatever one does inside, one has less than `π / 2` radii of light. -/
theorem time_left {r t θ φ s r' t' θ' φ' s' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (inside : ∀ x ∈ Icc a b, 0 < r x ∧ r x < 1) (inward : ∀ x ∈ Icc a b, r' x ≤ 0)
    (hr : ∀ x ∈ Icc a b, HasDerivAt r (r' x) x) (ht : ∀ x ∈ Icc a b, HasDerivAt t (t' x) x)
    (hθ : ∀ x ∈ Icc a b, HasDerivAt θ (θ' x) x) (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt s (s' x) x)
    (h : ∀ x ∈ Icc a b, s' x ^ 2 = watch (r x) (r' x) (t' x) (θ x) (θ' x) (φ' x)) : s b - s a < π / 2 := by
  have k := time_spent hab inside inward hr ht hθ hφ hs h
  obtain ⟨a0, a1⟩ := inside a (left_mem_Icc.mpr hab)
  obtain ⟨b0, b1⟩ := inside b (right_mem_Icc.mpr hab)
  have p := left_grows ⟨a0.le, a1.le⟩ (right_mem_Icc.mpr zero_le_one) a1
  have q := left_grows (left_mem_Icc.mpr zero_le_one) ⟨b0.le, b1.le⟩ b0
  rw [left_one] at p
  rw [left_zero] at q
  linarith

/-- One who lets go at the horizon and only falls is at `(1 + cos x) / 2` when the watch says `(x + sin x) / 2`, so that no more can be said
than `time_left` does: any time less than `π / 2` can be had. -/
theorem best {most : ℝ} (h : most < π / 2) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < π ∧
    (∀ x ∈ Icc a b, (0 < (1 + cos x) / 2 ∧ (1 + cos x) / 2 < 1) ∧ HasDerivAt (fun x => (1 + cos x) / 2) (-sin x / 2) x ∧ -sin x / 2 ≤ 0 ∧
      HasDerivAt (fun x => (x + sin x) / 2) ((1 + cos x) / 2) x ∧ ((1 + cos x) / 2) ^ 2 = watch ((1 + cos x) / 2) (-sin x / 2) 0 0 0 0) ∧
    most < (b + sin b) / 2 - (a + sin a) / 2 := by
  have c : ContinuousAt (fun e : ℝ => (π - e + sin (π - e)) / 2 - (e + sin e) / 2) 0 := by fun_prop
  have at0 : most < (fun e : ℝ => (π - e + sin (π - e)) / 2 - (e + sin e) / 2) 0 := by simpa using h
  obtain ⟨d, d0, near⟩ := Metric.eventually_nhds_iff.mp (c.eventually (lt_mem_nhds at0))
  obtain ⟨e, he⟩ : ∃ e, e = min (d / 2) 1 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  have ed : e < d := by have := min_le_left (d / 2) 1; rw [he]; linarith
  have p3 := pi_gt_three
  refine ⟨e, π - e, e0, by linarith, by linarith, fun x hx => ?_, near (by rw [Real.dist_eq, sub_zero, abs_of_pos e0]; exact ed)⟩
  have x0 : 0 < x := by linarith [hx.1]
  have xπ : x < π := by linarith [hx.2]
  have s0 : 0 < sin x := sin_pos_of_pos_of_lt_pi x0 xπ
  have sc := sin_sq_add_cos_sq x
  have c1 : cos x < 1 := by nlinarith
  have c2 : -1 < cos x := by nlinarith
  have n1 : 1 + cos x ≠ 0 := by linarith
  have n2 : 1 - cos x ≠ 0 := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ((hasDerivAt_cos x).const_add 1).div_const 2, by linarith,
    ((hasDerivAt_id' x).add (hasDerivAt_sin x)).div_const 2, ?_⟩
  have e2 : 1 / ((1 + cos x) / 2) - 1 = (1 - cos x) / (1 + cos x) := by field_simp; ring
  unfold watch
  rw [e2]
  have : (-sin x / 2) ^ 2 = (1 - cos x) * (1 + cos x) / 4 := by linear_combination sc / 4
  rw [this]
  field_simp
  ring

end BlackHole
