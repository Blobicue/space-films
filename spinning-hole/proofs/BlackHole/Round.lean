import BlackHole.Kerr

/-!
Where light goes round a hole that turns, and with it the edge of its dark, which `Hole::tables` in `scene/src/hole.rs` works out. Round one
that does not turn there is a single distance for that, 1.5 radii. Round one that turns there are many (`rounds_iff`), all between two
that are level with its turning (`between`): one with it, nearer in, and one against it, further out.

What light has when it goes round so is told by two numbers that it keeps: how much it turns with the hole, `l`, and Carter's, `q`, both for
an energy of 1. An eye far away sees the edge of the dark where these are, one point for each of the distances.

Bardeen found this in 1973. As in `Kerr.lean`, `M` is half the radius of a horizon that does not turn, and `a` how much the hole turns.
-/

namespace BlackHole.Round

open Real Set BlackHole.Kerr

/-- What pushes light in and out at `r`: it moves there with the root of this, and turns back where it is 0. -/
noncomputable def push (M a l q r : ℝ) : ℝ := (r ^ 2 + a ^ 2 - a * l) ^ 2 - (r ^ 2 - 2 * M * r + a ^ 2) * (q + (l - a) ^ 2)

/-- How that changes further out. -/
noncomputable def push' (M a l q r : ℝ) : ℝ := 4 * r * (r ^ 2 + a ^ 2 - a * l) - (2 * r - 2 * M) * (q + (l - a) ^ 2)

theorem push_deriv (M a l q r : ℝ) : HasDerivAt (push M a l q) (push' M a l q r) r := by
  have s : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have i : HasDerivAt (fun r : ℝ => r) 1 r := hasDerivAt_id' r
  have x : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2 - a * l) (2 * r) r := (s.add_const _).sub_const _
  have d : HasDerivAt (fun r : ℝ => r ^ 2 - 2 * M * r + a ^ 2) (2 * r - 2 * M * 1) r := (s.sub (i.const_mul (2 * M))).add_const _
  refine ((x.pow 2).sub (d.mul_const (q + (l - a) ^ 2))).congr_deriv ?_
  unfold push'
  push_cast
  ring

/-- How much light turns that goes round at `r`. -/
noncomputable def turnsAt (M a r : ℝ) : ℝ := (r ^ 2 + a ^ 2 - 2 * r * (r ^ 2 - 2 * M * r + a ^ 2) / (r - M)) / a

/-- Carter's number of light that goes round at `r`. -/
noncomputable def carterAt (M a r : ℝ) : ℝ := r ^ 3 * (4 * M * a ^ 2 - r * (r - 3 * M) ^ 2) / (a ^ 2 * (r - M) ^ 2)

/-- Light stays at `r`, being neither pushed in nor out, if it has these two numbers, and only then. Or it has none of what holds it from the
axis, `q + (l - a)² = 0`: that is light which goes straight in or out, and it stays nowhere outside. -/
theorem rounds_iff {M a l q r : ℝ} (ha : a ≠ 0) (hM : r ≠ M) (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    push M a l q r = 0 ∧ push' M a l q r = 0 ↔
      (l = turnsAt M a r ∧ q = carterAt M a r) ∨ (a * l = r ^ 2 + a ^ 2 ∧ q + (l - a) ^ 2 = 0) := by
  have hm : r - M ≠ 0 := sub_ne_zero.mpr hM
  have key : r ^ 2 + a ^ 2 - a * turnsAt M a r = 2 * r * (r ^ 2 - 2 * M * r + a ^ 2) / (r - M) := by
    unfold turnsAt
    rw [mul_div_cancel₀ _ ha]
    ring
  have both : carterAt M a r + (turnsAt M a r - a) ^ 2 = 4 * r ^ 2 * (r ^ 2 - 2 * M * r + a ^ 2) / (r - M) ^ 2 := by
    unfold carterAt turnsAt
    field_simp
    ring
  unfold push push'
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (r ^ 2 + a ^ 2 - a * l) * ((r ^ 2 + a ^ 2 - a * l) * (r - M) - 2 * r * (r ^ 2 - 2 * M * r + a ^ 2)) = 0 := by
      linear_combination (r - M) * h1 - (r ^ 2 - 2 * M * r + a ^ 2) / 2 * h2
    rcases mul_eq_zero.mp h3 with h | h
    · right
      refine ⟨by linarith, ?_⟩
      rw [h] at h1
      have : (r ^ 2 - 2 * M * r + a ^ 2) * (q + (l - a) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hD
    · left
      have x : r ^ 2 + a ^ 2 - a * l = 2 * r * (r ^ 2 - 2 * M * r + a ^ 2) / (r - M) := by
        rw [eq_div_iff hm]; linarith
      have e : l = turnsAt M a r := by
        have : a * l = a * turnsAt M a r := by linarith
        exact mul_left_cancel₀ ha this
      refine ⟨e, ?_⟩
      have k : q + (l - a) ^ 2 = 4 * r ^ 2 * (r ^ 2 - 2 * M * r + a ^ 2) / (r - M) ^ 2 := by
        refine mul_left_cancel₀ hD ?_
        have : (r ^ 2 - 2 * M * r + a ^ 2) * (q + (l - a) ^ 2) = (r ^ 2 + a ^ 2 - a * l) ^ 2 := by linarith
        rw [this, x, div_pow]
        ring
      rw [← e] at both
      linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2, key, both]
      constructor <;> field_simp <;> ring
    · have : r ^ 2 + a ^ 2 - a * l = 0 := by linarith
      rw [this, h2]
      constructor <;> ring

/-- Round a hole that does not turn there is one distance only, and one edge: where `Light.lean` has it. -/
theorem still_iff {M l q r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    push M 0 l q r = 0 ∧ push' M 0 l q r = 0 ↔ r = 3 * M ∧ q + l ^ 2 = 27 * M ^ 2 := by
  unfold push push'
  constructor
  · rintro ⟨h1, h2⟩
    have a : r ^ 4 = r * (r - 2 * M) * (q + l ^ 2) := by linear_combination h1
    have b : 2 * r ^ 3 = (r - M) * (q + l ^ 2) := by linear_combination h2 / 2
    have c : r ^ 4 * (r - 3 * M) = 0 := by linear_combination (-(r - M)) * a + r * (r - 2 * M) * b
    have e : r = 3 * M := by
      have := (mul_eq_zero.mp c).resolve_left (pow_pos hr 4).ne'
      linarith
    refine ⟨e, ?_⟩
    rw [e] at b
    have : 2 * M * (q + l ^ 2) = 2 * M * (27 * M ^ 2) := by linear_combination -b
    exact mul_left_cancel₀ (by positivity) this
  · rintro ⟨h1, h2⟩
    have h3 : q = 27 * M ^ 2 - l ^ 2 := by linarith
    rw [h1, h3]
    constructor <;> ring

/-- What tells if light that goes round at `r` can leave the plane of the hole's turning: it does if this is less than `4 M a²`. -/
noncomputable def level (M r : ℝ) : ℝ := r * (r - 3 * M) ^ 2

theorem level_falls {M : ℝ} : StrictAntiOn (level M) (Icc M (3 * M)) := by
  intro x hx y hy h
  unfold level
  obtain ⟨s, hs⟩ : ∃ s, s = 3 * M - x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * M - y := ⟨_, rfl⟩
  have ex : x = 3 * M - s := by linarith
  have ey : y = 3 * M - t := by linarith
  have t0 : 0 ≤ t := by linarith [hy.2]
  have st : t < s := by linarith
  have s2 : s ≤ 2 * M := by linarith [hx.1]
  have e : x * (x - 3 * M) ^ 2 - y * (y - 3 * M) ^ 2 =
      (s - t) * (s * (2 * M - s) + t * (2 * M - t) + (s * (2 * M - t) + t * (2 * M - s)) / 2) := by
    rw [ex, ey]; ring
  have a1 : 0 ≤ s * (2 * M - s) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ t * (2 * M - t) := mul_nonneg t0 (by linarith)
  have a3 : 0 < s * (2 * M - t) := mul_pos (by linarith) (by linarith)
  have a4 : 0 ≤ t * (2 * M - s) := mul_nonneg t0 (by linarith)
  have := mul_pos (sub_pos.mpr st) (by linarith : 0 < s * (2 * M - s) + t * (2 * M - t) + (s * (2 * M - t) + t * (2 * M - s)) / 2)
  linarith

theorem level_grows {M : ℝ} (hM : 0 < M) : StrictMonoOn (level M) (Ici (3 * M)) := by
  intro x hx y _ h
  have hx : 3 * M ≤ x := hx
  unfold level
  have a : (x - 3 * M) ^ 2 ≤ (y - 3 * M) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b : 0 < (y - 3 * M) ^ 2 := pow_pos (by linarith) 2
  calc x * (x - 3 * M) ^ 2 ≤ x * (y - 3 * M) ^ 2 := mul_le_mul_of_nonneg_left a (by linarith)
    _ < y * (y - 3 * M) ^ 2 := mul_lt_mul_of_pos_right h b

theorem carter_sign {M a r : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hr : M < r) : 0 ≤ carterAt M a r ↔ level M r ≤ 4 * M * a ^ 2 := by
  have p : 0 < a ^ 2 * (r - M) ^ 2 := mul_pos (by positivity) (pow_pos (by linarith) 2)
  have q : 0 < r ^ 3 := pow_pos (by linarith) 3
  unfold carterAt level
  constructor
  · intro h
    by_contra n
    have := mul_neg_of_pos_of_neg q (sub_neg.mpr (not_le.mp n))
    exact absurd h (not_le.mpr (div_neg_of_neg_of_pos this p))
  · exact fun h => div_nonneg (mul_nonneg q.le (sub_nonneg.mpr h)) p.le

/-- What pushes light from pole to pole, by the same two numbers: it can only be where this is not negative. -/
noncomputable def tilt (a l q θ : ℝ) : ℝ := q + cos θ ^ 2 * (a ^ 2 - l ^ 2 / sin θ ^ 2)

/-- Where Carter's number would be negative no light goes round, however it is tilted: it could be nowhere between the poles. -/
theorem no_other {M a r : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hr : M < r) (q : carterAt M a r < 0) {θ : ℝ} (hθ : sin θ ≠ 0) :
    tilt a (turnsAt M a r) (carterAt M a r) θ < 0 := by
  have a2 : 0 < a ^ 2 := by positivity
  have m : 0 < r - M := by linarith
  have hr0 : 0 < r := by linarith
  have far : 4 * M * a ^ 2 < level M r := by
    by_contra n
    exact absurd ((carter_sign hM ha hr).mpr (not_lt.mp n)) (not_le.mpr q)
  unfold level at far
  have e : a * turnsAt M a r * (r - M) = r ^ 2 * (3 * M - r) - a ^ 2 * (r + M) := by
    unfold turnsAt
    field_simp
    ring
  have big : a ^ 2 ≤ turnsAt M a r ^ 2 := by
    have sq : (a ^ 2) ^ 2 ≤ (a * turnsAt M a r) ^ 2 := by
      rcases le_total r (3 * M) with h | h
      · have k : 2 * a ^ 2 ≤ r * (3 * M - r) := by
          by_contra n
          have n := not_le.mp n
          have b : r * (3 * M - r) * (3 * M - r) ≤ 2 * a ^ 2 * (3 * M - r) := mul_le_mul_of_nonneg_right n.le (by linarith)
          have c : 2 * a ^ 2 * (3 * M - r) ≤ 2 * a ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith [show r * (r - 3 * M) ^ 2 = r * (3 * M - r) * (3 * M - r) by ring]
        have d := mul_le_mul_of_nonneg_left k hr0.le
        have : a ^ 2 ≤ a * turnsAt M a r := le_of_mul_le_mul_right (by linarith) m
        exact pow_le_pow_left₀ a2.le this 2
      · have d : 0 ≤ r ^ 2 * (r - 3 * M) := mul_nonneg (by positivity) (by linarith)
        have f : 0 < a ^ 2 * M := by positivity
        have : a ^ 2 ≤ -(a * turnsAt M a r) := le_of_mul_le_mul_right (by linarith) m
        have := pow_le_pow_left₀ a2.le this 2
        rwa [neg_sq] at this
    rw [mul_pow, pow_two (a ^ 2)] at sq
    exact le_of_mul_le_mul_left sq a2
  have s : 0 < sin θ ^ 2 := by positivity
  have t : a ^ 2 ≤ turnsAt M a r ^ 2 / sin θ ^ 2 := by
    rw [le_div_iff₀ s]
    have : a ^ 2 * sin θ ^ 2 ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) a2.le
    linarith
  have := mul_nonneg (sq_nonneg (cos θ)) (sub_nonneg.mpr t)
  unfold tilt
  linarith

/-- Round a hole that turns, light can go round at all distances between two and at no other outside, `r₁` nearer in than round one that does
not turn, and `r₂` further out: from `3 M` in to no nearer than the horizon, and out to `4 M` at most. At those two it stays in the plane of
the turning; in between it goes up and down as well. -/
theorem between {M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) (haM : a ^ 2 ≤ M ^ 2) :
    ∃ r₁ r₂, M ≤ r₁ ∧ r₁ < 3 * M ∧ 3 * M < r₂ ∧ r₂ ≤ 4 * M ∧ level M r₁ = 4 * M * a ^ 2 ∧ level M r₂ = 4 * M * a ^ 2 ∧
      (∀ h, M ≤ h → h ^ 2 - 2 * M * h + a ^ 2 = 0 → h ≤ r₁) ∧ ∀ r, M < r → (0 ≤ carterAt M a r ↔ r₁ ≤ r ∧ r ≤ r₂) := by
  have a2 : 0 < a ^ 2 := by positivity
  have c : Continuous (level M) := by unfold level; fun_prop
  have up : 0 < 4 * M * a ^ 2 := by positivity
  have most : 4 * M * a ^ 2 ≤ 4 * M ^ 3 := by nlinarith
  have at3 : level M (3 * M) = 0 := by unfold level; ring
  have at1 : level M M = 4 * M ^ 3 := by unfold level; ring
  have at4 : level M (4 * M) = 4 * M ^ 3 := by unfold level; ring
  obtain ⟨r₁, h₁, e₁⟩ := intermediate_value_Icc' (by linarith : M ≤ 3 * M) c.continuousOn
    (show 4 * M * a ^ 2 ∈ Icc (level M (3 * M)) (level M M) by rw [at3, at1]; exact ⟨up.le, most⟩)
  obtain ⟨r₂, h₂, e₂⟩ := intermediate_value_Icc (by linarith : 3 * M ≤ 4 * M) c.continuousOn
    (show 4 * M * a ^ 2 ∈ Icc (level M (3 * M)) (level M (4 * M)) by rw [at3, at4]; exact ⟨up.le, most⟩)
  have l₁ : r₁ < 3 * M := lt_of_le_of_ne h₁.2 fun h => by rw [h, at3] at e₁; linarith
  have l₂ : 3 * M < r₂ := lt_of_le_of_ne h₂.1 fun h => by rw [← h, at3] at e₂; linarith
  refine ⟨r₁, r₂, h₁.1, l₁, l₂, h₂.2, e₁, e₂, fun h hh hD => ?_, fun r hr => ?_⟩
  · have h3 : h ≤ 3 * M := by nlinarith
    by_contra n
    have := level_falls h₁ ⟨hh, h3⟩ (not_le.mp n)
    rw [e₁] at this
    have e : level M h - 4 * M * a ^ 2 = h * (h - M) ^ 2 := by unfold level; linear_combination (-4 * M) * hD
    have : 0 ≤ h * (h - M) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · rw [carter_sign hM ha hr]
    rcases le_total r (3 * M) with h | h
    · constructor
      · intro k
        refine ⟨?_, by linarith⟩
        by_contra n
        have := level_falls ⟨hr.le, h⟩ h₁ (not_le.mp n)
        linarith
      · rintro ⟨k, -⟩
        rw [← e₁]
        exact level_falls.antitoneOn h₁ ⟨hr.le, h⟩ k
    · constructor
      · intro k
        refine ⟨by linarith, ?_⟩
        by_contra n
        have := level_grows hM l₂.le h (not_le.mp n)
        linarith
      · rintro ⟨-, k⟩
        rw [← e₂]
        exact (level_grows hM).monotoneOn h l₂.le k

end BlackHole.Round
