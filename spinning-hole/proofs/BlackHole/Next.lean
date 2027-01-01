import BlackHole.Legs

/-!
The second term of the light-ring law, with a bound on what is left. `Rate.lean` says that what light turns by is `log (1 + 2 √3 κ / β) / κ`, for light that passes `β` outside of the edge of the
dark of a hole that lacks `κ` of the fastest, but for some thousand times `log (2 / β)`. Here is what comes next: `- 2 √3 / 9 * log (β (β + 2 √3 κ))`, and a constant for each of the two places that
light goes between (`place`). With these, what is left is no more than `κ + β / 2` times `150 log (2 / β) + 15 / (1 - 1 / rs)² + 15 / (1 - 1 / ro)²` (`next_term`). As `κ` and `β` go to 0, so does that, whatever `β / κ` does,
as long as `κ log (1 / β)` goes to 0 too. For light so near to the edge that it does not, which has gone round some `1 / κ²` times, the bound holds but says little.

The formula is not ours. For light from far away to far away it is equation (65) of A. Chowdhury, arXiv 2610.02900 (2026), who found it by matching the way near the horizon to the way further out, for
light with `β / κ` held fast, with a rest that goes to 0. What is new here is the proof, that it holds over the whole range at once, `β / κ` near 0 and large too, and the number for how much is left.
`far_away` is that our constant is that paper's. In numbers what is left is more than a hundred times less than the bound.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

set_option maxHeartbeats 1000000 in
-- Many short steps in one count.
/-- Light and hole as `Turns` has them. -/
theorem turns_of {ν s : ℝ} (n0 : 0 < ν) (s0 : ν < s) (sh : s < 1 / 250) (hk : lack ν ≤ 1 / 1000) : ∃ n l r c, Turns (hole ν) (side ν s) (2 - s) n l (lack ν) r c (side ν s - edge ν) s ∧
    ∀ us, 0 ≤ us → us ≤ 99 / 50 → round_leg (hole ν) us (2 - s) = ∫ y in (0 : ℝ)..√(2 - s - us), 8 * (y ^ 2 + (1 + hole ν / side ν s - (2 - s))) /
      ((1 - lack ν ^ 2) * ((y ^ 2 + (2 / (1 + lack ν) - (2 - s))) * (y ^ 2 + (2 / (1 - lack ν) - (2 - s)))) * (√(y ^ 2 + (n - (2 - s))) * √(2 - s + l - y ^ 2))) := by
  have n1 : ν < 1 / 10 := by linarith
  have s1 : s < 1 / 10 := by linarith
  have ss : 0 < s := by linarith
  have a0 := hole_pos n0 n1
  have S0 := (side_eq n0 n1 s0 s1).2
  have quad := side_quad n0 n1 s0 s1
  have turn := side_turn n0 n1 s0 s1
  have r2 := (root_sq n0 n1 s0 s1).2
  have out := outside n0 n1 s0 s1 le_rfl (by linarith)
  have f0 := far_pos n0 n1 s0 s1
  have L2 : lack ν ^ 2 = 1 - 4 * hole ν ^ 2 := sq_sqrt (lack_small n0 n1).2.le
  have k0 : 0 < lack ν := sqrt_pos.mpr (lack_small n0 n1).2
  have gap : 0 < side ν s - edge ν := (half_rate le_rfl (by norm_num) n0 s0 (by linarith)).1
  have far_eq : far ν s = 2 / (2 - s) - side ν s ^ 2 * (2 - s) ^ 2 := rfl
  have wayS : ∀ y, way ν s y = 2 * (4 * (root ν s / (2 * (2 - s)) + side ν s * y ^ 2) / ((s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2)) /
      √(far ν s + (side ν s * (3 * side ν s * (2 - s) - side ν s - 2 * hole ν) - side ν s ^ 2 * y ^ 2) * y ^ 2) := fun y => by
    unfold way
    rw [over_is n0 n1 s0 s1, under_is n0 n1 s0 s1]
  -- the angle of the hole
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / √(4 - 2 * ν) := ⟨_, rfl⟩
  have P0 : 0 < √(4 - 2 * ν) := sqrt_pos.mpr (by linarith)
  have P2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have t0 : 0 < t := by rw [ht]; positivity
  have t2 : t ^ 2 * (4 - 2 * ν) = 1 := by rw [ht, div_pow, P2, one_pow]; exact one_div_mul_cancel (by linarith)
  have t3 : 1 < 4 * t ^ 2 := by nlinarith [mul_pos n0 (pow_pos t0 2)]
  have t4 : 4 * t ^ 2 ≤ 1.01 := by nlinarith [mul_pos n0 (pow_pos t0 2)]
  have ta : 2 * hole ν = 3 * t - 4 * t ^ 3 := by unfold hole turning; rw [ht]; field_simp
  have tE : edge ν = 4 * t ^ 3 := by unfold edge; rw [ht]; field_simp
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  obtain ⟨e, he⟩ : ∃ e, e = √(1 - t ^ 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact sqrt_pos.mpr (by linarith)
  have e2 : e ^ 2 = 1 - t ^ 2 := by rw [he]; exact sq_sqrt (by linarith)
  have rP : (√3 / 2 * t - e / 2) * (√3 * t + e) = (4 * t ^ 2 - 1) / 2 := by linear_combination t ^ 2 / 2 * q2 - e2 / 2
  have t5 : 1 / 2 ≤ t := by nlinarith
  have den : 0.866 ≤ √3 * t + e := by nlinarith
  have r0 : 0 < √3 / 2 * t - e / 2 := (pos_iff_pos_of_mul_pos (by rw [rP]; linarith)).mpr (by linarith)
  have r1 : √3 / 2 * t - e / 2 ≤ 1 / 10 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √3 / 2 * t - e / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = t / 2 + √3 / 2 * e := ⟨_, rfl⟩
  rw [← hr] at r0 r1
  have c0 : 0 < c := by rw [hc]; positivity
  have rc : c ^ 2 + r ^ 2 = 1 := by rw [hc, hr]; linear_combination (e ^ 2 / 4 + t ^ 2 / 4) * q2 + e2
  have ct : c / 2 + √3 / 2 * r = t := by rw [hc, hr]; linear_combination t / 4 * q2
  have ac : 2 * hole ν = 4 * c ^ 3 - 3 * c := by rw [ta, hc]; linear_combination -(e ^ 3 * √3 / 2 + 3 * e ^ 2 * t / 2) * q2 - (3 * e * √3 / 2 + 9 * t / 2) * e2
  have kr : lack ν = 3 * r - 4 * r ^ 3 := by
    have pos : 0 ≤ 3 * r - 4 * r ^ 3 := by
      have : r ^ 3 ≤ 1 / 100 * r := by nlinarith [mul_pos r0 r0]
      linarith
    refine (sq_eq_sq₀ k0.le pos).mp ?_
    rw [L2, show 4 * hole ν ^ 2 = (2 * hole ν) ^ 2 by ring, ac]
    linear_combination -(16 * c ^ 4 - 16 * c ^ 2 * r ^ 2 - 8 * c ^ 2 + 16 * r ^ 4 - 8 * r ^ 2 + 1) * rc
  have bS : side ν s = 4 * (c / 2 + √3 / 2 * r) ^ 3 + (side ν s - edge ν) := by rw [ct, tE]; ring
  have legs := fun us => leg_way n0 n1 s0 s1 us
  generalize lack ν = k at *
  generalize far ν s = F at *
  generalize side ν s - edge ν = β at *
  generalize side ν s = S at *
  generalize hole ν = a at *
  generalize root ν s = R at *
  generalize hm : 2 - s = m at *
  have m0 : 0 < m := by linarith
  -- the other two zeros
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + 2 * a / S - m := ⟨_, rfl⟩
  have Sg : S * g = S + 2 * a - S * m := by rw [hg]; field_simp
  have g1 : S ^ 2 * m ^ 2 * g = 1 := by linear_combination S * m ^ 2 * Sg + quad
  have g0 : 0 < g := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ S ^ 2 * m ^ 2) h
    linarith
  obtain ⟨W, hW⟩ : ∃ W, W = √(g ^ 2 + 4 * (m * g)) := ⟨_, rfl⟩
  have W2 : W ^ 2 = g ^ 2 + 4 * (m * g) := by rw [hW]; exact sq_sqrt (by positivity)
  have W1 : g < W := by rw [hW]; exact lt_sqrt_of_sq_lt (by linarith [mul_pos m0 g0])
  have nl : (W + g) / 2 * ((W - g) / 2) = m * g := by linear_combination W2 / 4
  have flat : (W + g) / 2 * ((W - g) / 2) = m * ((W + g) / 2 - (W - g) / 2) := by rw [nl]; ring
  have l0 : 0 < (W - g) / 2 := by linarith
  have far' : S ^ 2 * (((W + g) / 2 - m) * (m + (W - g) / 2)) = F := by
    have : 2 / m = 2 * (S ^ 2 * m * g) := by rw [div_eq_iff m0.ne']; linear_combination -2 * g1
    rw [far_eq, this]
    linear_combination S ^ 2 * nl
  have mn : m < (W + g) / 2 := by
    have h : 0 < S ^ 2 * (((W + g) / 2 - m) * (m + (W - g) / 2)) := by rw [far']; exact f0
    have h2 := (mul_pos_iff_of_pos_left (by positivity)).mp h
    have h3 := (mul_pos_iff_of_pos_right (by linarith : 0 < m + (W - g) / 2)).mp h2
    linarith
  have C : S * (1 + a / S - m) = R / (2 * m) := by
    have h : S * (a / S) = a := mul_div_cancel₀ a S0.ne'
    linear_combination h + turn
  have out' : m < 2 / (1 + k) := by
    rw [lt_div_iff₀ (by linarith)]
    have h1 : (k * m) ^ 2 < s ^ 2 := by
      have : 0 < s ^ 2 := by positivity
      rw [mul_pow, L2]
      linarith
    have h2 := (sq_lt_sq₀ (by positivity) ss.le).mp h1
    linarith
  refine ⟨(W + g) / 2, (W - g) / 2, r, c, ?_, fun us hu hu2 => ?_⟩
  · refine ⟨a0, S0, l0, mn, k0, hk, L2, r0, r1, c0, rc, kr, ac, ?_, ?_, flat, hm.symm, ss, sh, out', ?_, gap, bS⟩
    · linear_combination -Sg
    · linear_combination S ^ 2 * m * nl + g1
    · refine (mul_pos_iff_of_pos_left S0).mp ?_
      rw [C]; positivity
  · rw [legs]
    have Y2 : √(m - us) ^ 2 = m - us := sq_sqrt (by linarith)
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le (sqrt_nonneg _)] at hy
    have yy : y ^ 2 ≤ m := (pow_le_pow_left₀ hy.1 hy.2 2).trans (by linarith)
    have w0 : 0 ≤ y ^ 2 := sq_nonneg y
    change way ν s y = _
    rw [wayS]
    have h1 : 0 < 1 + k := by linarith
    have h2 : 0 < 1 - k := by linarith
    have D : (s + y ^ 2) ^ 2 - (1 - 4 * a ^ 2) * (2 - (s + y ^ 2)) ^ 2 = (1 - k ^ 2) * ((y ^ 2 + (2 / (1 + k) - m)) * (y ^ 2 + (2 / (1 - k) - m))) := by
      rw [← L2, show s = 2 - m by linarith]
      field_simp
      ring
    have U : F + (S * (3 * S * m - S - 2 * a) - S ^ 2 * y ^ 2) * y ^ 2 = S ^ 2 * ((y ^ 2 + ((W + g) / 2 - m)) * (m + (W - g) / 2 - y ^ 2)) := by
      linear_combination S * y ^ 2 * Sg - far'
    have a1 : 0 < y ^ 2 + ((W + g) / 2 - m) := by linarith
    have a2 : 0 < m + (W - g) / 2 - y ^ 2 := by linarith
    have b1 : 0 < y ^ 2 + (2 / (1 + k) - m) := by linarith
    have b2 : 0 < y ^ 2 + (2 / (1 - k) - m) := by
      have : 2 / (1 + k) ≤ 2 / (1 - k) := by gcongr; linarith
      linarith
    have b3 : 0 < 1 - k ^ 2 := by nlinarith
    rw [D, U, ← C, sqrt_mul (by positivity), sqrt_sq S0.le, sqrt_mul a1.le]
    have d1 : 0 < √(y ^ 2 + ((W + g) / 2 - m)) := sqrt_pos.mpr a1
    have d2 : 0 < √(m + (W - g) / 2 - y ^ 2) := sqrt_pos.mpr a2
    generalize 1 + a / S - m = C' at *
    generalize y ^ 2 + (2 / (1 + k) - m) = A at *
    generalize y ^ 2 + (2 / (1 - k) - m) = A' at *
    generalize √(y ^ 2 + ((W + g) / 2 - m)) = B at *
    generalize √(m + (W - g) / 2 - y ^ 2) = B' at *
    generalize 1 - k ^ 2 = K at *
    field_simp
    ring

/-- Both halves, in the units of the other files. -/
theorem second {us ue ν s : ℝ} (hs : 0 ≤ us) (hs2 : us ≤ 99 / 50) (he : 0 ≤ ue) (he2 : ue ≤ 99 / 50) (n0 : 0 < ν) (s0 : ν < s) (sh : s < 1 / 250) (hk : lack ν ≤ 1 / 1000) :
    |round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s) -
      (log (1 + √3 * lack ν / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))) / lack ν -
        2 * √3 / 9 * log ((passing (hole ν) (2 - s) - passing (hole ν) (2 - ν)) * (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) + √3 * lack ν)) + rest us + rest ue)| ≤
      (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) + lack ν) *
        (150 * log (1 / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))) + 60 / (2 - us) ^ 2 + 60 / (2 - ue) ^ 2) := by
  obtain ⟨n, l, r, c, T, legs⟩ := turns_of n0 s0 sh hk
  have A := T.leg_law hs hs2
  have B := T.leg_law he he2
  rw [← legs us hs hs2] at A
  rw [← legs ue he he2] at B
  rw [outside_by n0 (by linarith)]
  have k0 := T.k0
  generalize side ν s - edge ν = β at *
  generalize lack ν = k at *
  have e : log (1 + √3 * k / β) / k = log (1 + √3 * k / β) / (2 * k) + log (1 + √3 * k / β) / (2 * k) := by field_simp; norm_num
  rw [e]
  have target : (β + k) * (150 * log (1 / β) + 60 / (2 - us) ^ 2 + 60 / (2 - ue) ^ 2) =
      (β + k) * (75 * log (1 / β) + 60 / (2 - us) ^ 2) + (β + k) * (75 * log (1 / β) + 60 / (2 - ue) ^ 2) := by ring
  rw [target]
  obtain ⟨a1, a2⟩ := abs_le.mp A
  obtain ⟨b1, b2⟩ := abs_le.mp B
  rw [abs_le]
  constructor <;> linarith

theorem place_rest {x : ℝ} (h : x < 1) : place x = rest (2 * x) + √3 / 9 * log 4 := by
  have p : 0 < 1 - x := by linarith
  have l : log (72 * (1 - x)) = log (18 * (2 - 2 * x)) + log 2 := by
    rw [← log_mul (by linarith) two_ne_zero]; congr 1; ring
  have l4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have f : 4 * √3 / (3 * (2 - 2 * x)) = 2 * √3 / (3 * (1 - x)) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  unfold place rest
  rw [l, l4, f]
  ring

/-- From far away to far away it is the constant of Chowdhury's equation (65), for a weight of 1. -/
theorem far_away : place 0 + place 0 = 4 * √3 / 9 * (3 + log (36 * (2 - √3))) - 4 / 3 := by
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have h1 : 0 < 2 - √3 := by linarith
  have h2 : 0 < √3 + 1 := by linarith
  have l1 : log (72 * (2 - √3)) = 2 * log 2 + log (36 * (2 - √3)) - log 2 := by
    rw [show 72 * (2 - √3) = 2 * (36 * (2 - √3)) by ring, log_mul two_ne_zero (by positivity)]; ring
  have l2 : 2 * log (√3 + 1) + log (2 - √3) = log 2 := by
    have e : (√3 + 1) ^ 2 * (2 - √3) = 2 := by linear_combination -√3 * q2
    have := congrArg log e
    rw [log_mul (by positivity) h1.ne', log_pow] at this
    push_cast at this
    exact this
  have l3 : log 72 = log 36 + log 2 := by rw [← log_mul (by norm_num) two_ne_zero]; norm_num
  have l4 : log (36 * (2 - √3)) = log 36 + log (2 - √3) := log_mul (by norm_num) h1.ne'
  have f : √3 / (√3 + 1) = (3 - √3) / 2 := by rw [div_eq_div_iff h2.ne' two_ne_zero]; linear_combination q2
  unfold place
  simp only [mul_zero, add_zero, sub_zero, mul_one, sqrt_one]
  rw [l3, l4, f]
  linear_combination -(4 * √3 / 9) * l2 - 4 / 9 * q2

/-- The light-ring law with its second term, in the units of the papers: the weight of the hole is 1 and it turns with `a = √(1 - κ²)`. Light comes from `1 / xs` and is seen at `1 / xo`, where
`0` is for far away; it passes at `b`, turns back at `r₀` and turns by `T` in all. `bc` is the edge of the dark, for the light that can only just go round, at `rc`. -/
theorem next_term {xs xo κ : ℝ} (hs : 0 ≤ xs) (hs' : xs ≤ 50 / 51) (ho : 0 ≤ xo) (ho' : xo ≤ 50 / 51) (k0 : 0 < κ) (k1 : κ ≤ 1 / 1000) : ∃ rc bc, 1 < rc ∧ rc < 1 + 1 / 500 ∧
    (∀ r, 0 < r → depth (√(1 - κ ^ 2) / 2) (bc / 2) (2 / r) = (1 - rc / r) ^ 2 * (1 + 2 * (rc / r))) ∧
    ∀ r₀, rc < r₀ → r₀ < 1 + 1 / 500 → ∃ b, bc < b ∧ b = 2 * passing (√(1 - κ ^ 2) / 2) (2 / r₀) ∧ depth (√(1 - κ ^ 2) / 2) (b / 2) (2 / r₀) = 0 ∧
      ∀ T, T = round_leg (√(1 - κ ^ 2) / 2) (2 * xs) (2 / r₀) + round_leg (√(1 - κ ^ 2) / 2) (2 * xo) (2 / r₀) →
        |T - (log (1 + 2 * √3 * κ / (b - bc)) / κ - 2 * √3 / 9 * log ((b - bc) * (b - bc + 2 * √3 * κ)) + place xs + place xo)| ≤
          (κ + (b - bc) / 2) * (150 * log (2 / (b - bc)) + 15 / (1 - xs) ^ 2 + 15 / (1 - xo) ^ 2) := by
  have big : κ < lack (1 / 400) := by
    unfold lack
    rw [lack_sq (by norm_num) (by norm_num)]
    refine lt_sqrt_of_sq_lt (lt_of_le_of_lt (pow_le_pow_left₀ k0.le k1 2) ?_)
    norm_num
  obtain ⟨ν, n0, nh, lk, hk⟩ := faster_hole (ν₁ := 1 / 400) (by norm_num) (by norm_num) k0 big
  have n1 : ν < 1 / 10 := by linarith
  have c : 0 < 2 - ν := by linarith
  refine ⟨2 / (2 - ν), 2 * passing (hole ν) (2 - ν), by rw [lt_div_iff₀ c]; linarith, by rw [div_lt_iff₀ c]; linarith, fun r r0 => ?_, fun r₀ g1 g2 => ?_⟩
  · rw [← hk, mul_div_cancel_left₀ _ two_ne_zero, edge_circles n0 n1]
    congr 2
    · congr 1; field_simp
    · congr 1; field_simp
  · have r1 : 0 < r₀ := (by positivity : 0 < 2 / (2 - ν)).trans g1
    obtain ⟨s, hs₀⟩ : ∃ s, s = 2 - 2 / r₀ := ⟨_, rfl⟩
    have e : 2 / r₀ = 2 - s := by rw [hs₀]; ring
    have s0 : ν < s := by
      rw [div_lt_iff₀ c] at g1
      have : 2 / r₀ < 2 - ν := by rw [div_lt_iff₀ r1]; linarith
      linarith
    have sh : s < 1 / 250 := by
      have : 2 - 1 / 250 < 2 / r₀ := by rw [lt_div_iff₀ r1]; linarith
      linarith
    obtain ⟨p, p1, _⟩ := half_rate le_rfl (by norm_num) n0 s0 (by linarith)
    have R := second (by linarith : 0 ≤ 2 * xs) (by linarith) (by linarith : 0 ≤ 2 * xo) (by linarith) n0 s0 sh (by rw [lk]; exact k1)
    rw [← outside_by n0 n1] at p p1
    refine ⟨2 * passing (hole ν) (2 - s), by linarith, by rw [← hk, e], ?_, fun T hT => ?_⟩
    · rw [← hk, e, mul_div_cancel_left₀ _ two_ne_zero]
      exact turns_back n0 n1 s0 (by linarith)
    · rw [← hk, e] at hT
      rw [← hT, lk] at R
      rw [← mul_sub]
      generalize passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) = β at *
      have r3 : 0 < √3 := root_three.1
      have q1 : 2 * √3 * κ / (2 * β) = √3 * κ / β := by rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
      have q2 : 2 / (2 * β) = 1 / β := by field_simp
      have q3 : log (2 * β * (2 * β + 2 * √3 * κ)) = log 4 + log (β * (β + √3 * κ)) := by
        rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
      have q4 : ∀ x : ℝ, x ≤ 50 / 51 → 60 / (2 - 2 * x) ^ 2 = 15 / (1 - x) ^ 2 := fun x hx => by
        have : 0 < 1 - x := by linarith
        have : 0 < 2 - 2 * x := by linarith
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      rw [q1, q2, q3, place_rest (by linarith), place_rest (by linarith), mul_div_cancel_left₀ _ two_ne_zero, ← q4 xs hs', ← q4 xo ho', add_comm κ β]
      refine le_trans (le_of_eq ?_) R
      congr 1
      ring

end BlackHole.Between
