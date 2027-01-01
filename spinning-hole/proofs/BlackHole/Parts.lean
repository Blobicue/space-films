import BlackHole.Slope

/-!
Where the second term of the light-ring law comes from. The way of light in the plane of the gas, from where it turns back outwards, falls into three parts that add up to all of it (`three_parts`):
one that both horizons pull at, which has a whole sum in logarithms (`reach`), one that only the place where it turns back does, a logarithm too, and a smooth rest. Nothing is left out there.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- Light and hole, by what the equation of the way is zero at: `m` where the light turns back, `n` further in, and `-l`. The hole turns with `a`, half of `cos 3φ` for the small angle of which
`r` is the sine and `c` the cosine, and lacks `k` of the fastest. `S` is by how much light passes further out than `a`, and `β` how far outside of the edge of the dark. -/
structure Turns (a S m n l k r c β s : ℝ) : Prop where
  a0 : 0 < a
  S0 : 0 < S
  l0 : 0 < l
  mn : m < n
  k0 : 0 < k
  k1 : k ≤ 1 / 1000
  ak : k ^ 2 = 1 - 4 * a ^ 2
  r0 : 0 < r
  r1 : r ≤ 1 / 10
  c0 : 0 < c
  rc : c ^ 2 + r ^ 2 = 1
  kr : k = 3 * r - 4 * r ^ 3
  ac : 2 * a = 4 * c ^ 3 - 3 * c
  sum : 2 * a = S * (n + m - l - 1)
  prod : S ^ 2 * (m * n * l) = 1
  flat : n * l = m * (n - l)
  ms : m = 2 - s
  s0 : 0 < s
  s1 : s < 1 / 250
  out : m < 2 / (1 + k)
  front : 0 < 1 + a / S - m
  b0 : 0 < β
  bS : S = 4 * (c / 2 + √3 / 2 * r) ^ 3 + β

theorem root_three : 0 < √3 ∧ √3 ^ 2 = 3 ∧ 1.732 ≤ √3 ∧ √3 ≤ 1.7321 :=
  ⟨sqrt_pos.mpr (by norm_num), sq_sqrt (by norm_num), le_sqrt_of_sq_le (by norm_num), sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

section
variable {a S m n l k r c β s : ℝ} (T : Turns a S m n l k r c β s)
include T

theorem Turns.cubic : S * l ^ 2 * (S * (l + 1) + 2 * a) = 1 := by
  linear_combination S * l ^ 2 * T.sum + T.prod + S ^ 2 * l * T.flat

theorem Turns.angle : r ≤ 0.3334 * k ∧ k ≤ 3 * r ∧ 1 - r ^ 2 ≤ c ∧ c ≤ 1 := by
  have r0 := T.r0
  have r1 := T.r1
  have k1 := T.k1
  have kr := T.kr
  have c0 := T.c0
  have rc := T.rc
  have r3 : 0 ≤ r ^ 3 := by positivity
  have h1 : r ^ 3 ≤ 1 / 100 * r := by nlinarith
  have h2 : r ≤ 1 / 2000 := by linarith
  have h3 : r ^ 3 ≤ 1 / 4000000 * r := by nlinarith
  have h4 : c ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith, h4⟩

theorem Turns.about_a : 1 - 0.51 * k ^ 2 ≤ 2 * a ∧ 2 * a ≤ 1 := by
  have k0 := T.k0
  have k1 := T.k1
  have ak := T.ak
  have a0 := T.a0
  have k2 : k ^ 2 ≤ 1 / 1000000 := by nlinarith
  have k4 : 0 ≤ k ^ 2 := by positivity
  constructor
  · refine (sq_le_sq₀ (by linarith) (by linarith)).mp ?_
    nlinarith
  · nlinarith

/-- The place on the edge of the dark, and its likeness on the other side. -/
theorem Turns.places : 1 / 2 ≤ c / 2 + √3 / 2 * r ∧ c / 2 - √3 / 2 * r ≤ 1 / 2 ∧ 0 < c / 2 - √3 / 2 * r ∧
    4 * (c / 2 + √3 / 2 * r) ^ 3 = 3 * (c / 2 + √3 / 2 * r) - 2 * a ∧ 4 * (c / 2 - √3 / 2 * r) ^ 3 = 3 * (c / 2 - √3 / 2 * r) - 2 * a := by
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  obtain ⟨h1, h2, h3, h4⟩ := T.angle
  have r0 := T.r0
  have k1 := T.k1
  have r5 : r ≤ 1 / 2000 := by linarith
  have rr : r ^ 2 ≤ 1 / 2000 * r := by nlinarith
  have qr : 1.732 * r ≤ √3 * r := by gcongr
  have qr' : √3 * r ≤ 1.7321 * r := by gcongr
  have rc := T.rc
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [T.ac]
    linear_combination (3 * c * r ^ 2 / 2 + √3 * r ^ 3 / 2) * q2 + (9 * c / 2 + 3 * √3 * r / 2) * rc
  · rw [T.ac]
    linear_combination (3 * c * r ^ 2 / 2 - √3 * r ^ 3 / 2) * q2 + (9 * c / 2 - 3 * √3 * r / 2) * rc

/-- How much is how small: all goes with `β + k`. -/
theorem Turns.sizes : β + k ≤ 1 / 200 ∧ 1 / 2 ≤ S ∧ S ≤ 1 / 2 + (β + 0.87 * k) ∧ S ≤ 0.504 := by
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  obtain ⟨h1, h2, h3, h4⟩ := T.angle
  obtain ⟨p1, _, _, _, _⟩ := T.places
  obtain ⟨a1, a2⟩ := T.about_a
  have r0 := T.r0
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have bS := T.bS
  have s0 := T.s0
  have s1 := T.s1
  have ms := T.ms
  have S0 := T.S0
  have r5 : r ≤ 1 / 2000 := by linarith
  have qr' : √3 * r ≤ 1.7321 * r := by gcongr
  obtain ⟨x, hx⟩ : ∃ x, x = c / 2 + √3 / 2 * r - 1 / 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.86605 * r := by rw [hx]; linarith
  have x2 : x ≤ 1 / 2000 := by linarith
  have e : 4 * (c / 2 + √3 / 2 * r) ^ 3 = 1 / 2 + 3 * x + 6 * x ^ 2 + 4 * x ^ 3 := by
    have : c / 2 + √3 / 2 * r = 1 / 2 + x := by linarith
    rw [this]; ring
  have x3 : 6 * x ^ 2 + 4 * x ^ 3 ≤ 0.006 * x := by
    have h1 : x ^ 2 ≤ 1 / 2000 * x := by nlinarith
    have h2 : x ^ 3 ≤ 1 / 2000 * x := by nlinarith [sq_nonneg x]
    linarith
  have x4 : 0 ≤ 6 * x ^ 2 + 4 * x ^ 3 := by positivity
  have up : S * m * (m - 1) ≤ 1 := by
    by_contra h
    push Not at h
    have key : (m - 1) * (S * m) ^ 2 - 2 * a * m * (S * m) + 1 = 0 := by linear_combination -(S * m ^ 2) * T.sum - T.prod + S ^ 2 * m * T.flat
    have m1 : 0 < m - 1 := by linarith
    have m2 : m - 1 ≤ 1 := by linarith
    have Sm : 0 < S * m := mul_pos S0 (by linarith)
    have g1 : 0 < S * m - 1 := by
      have : S * m * (m - 1) ≤ S * m * 1 := by gcongr
      linarith
    have g2 : 0 < (m - 1) * (S * m) - 1 := by linarith
    have g3 := mul_pos g1 g2
    have g4 : 2 * a * (m * (S * m)) ≤ 1 * (m * (S * m)) := by
      have : 0 < m := by linarith
      gcongr
    linarith
  have S5 : S ≤ 0.504 := by
    have m1 : 1.996 ≤ m := by linarith
    have : 1.996 * 0.996 ≤ m * (m - 1) := by nlinarith
    have : S * (1.996 * 0.996) ≤ S * (m * (m - 1)) := by gcongr
    nlinarith
  refine ⟨by linarith, by linarith, by linarith, S5⟩

theorem Turns.about_l : |l - 1| ≤ 7 / 5 * (β + k) := by
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨a1, a2⟩ := T.about_a
  have l0 := T.l0
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have cub := T.cubic
  have a3 : 1 - k ≤ 2 * a := by nlinarith
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    obtain ⟨X, hX⟩ : ∃ X, X = β + k := ⟨_, rfl⟩
    have X00 : 0 < X := by linarith
    have X0 := X00.le
    have X1 : X ≤ 1 / 200 := by linarith
    have l1 : l ≤ 1 - 7 / 5 * X := by linarith
    have SX : S ≤ 1 / 2 + X := by linarith
    have g : S * l ^ 2 * (S * (l + 1) + 2 * a) ≤ (1 / 2 + X) * (1 - 7 / 5 * X) ^ 2 * ((1 / 2 + X) * ((1 - 7 / 5 * X) + 1) + 1) := by
      have S0 := T.S0
      have a0 := T.a0
      gcongr
    rw [cub] at g
    have : (1 / 2 + X) * (1 - 7 / 5 * X) ^ 2 * ((1 / 2 + X) * ((1 - 7 / 5 * X) + 1) + 1) < 1 := by
      have e : (1 / 2 + X) * (1 - 7 / 5 * X) ^ 2 * ((1 / 2 + X) * ((1 - 7 / 5 * X) + 1) + 1) =
          1 - X * (3 / 20 + X * (243 / 50 - X * (1057 / 500 + X * (637 / 125 - X * (343 / 125))))) := by ring
      rw [e]
      have h1 : X * (637 / 125 - X * (343 / 125)) ≤ 1 := by nlinarith
      have h2 : X * (1057 / 500 + X * (637 / 125 - X * (343 / 125))) ≤ 1 := by nlinarith
      have h3 : 0 ≤ X * (243 / 50 - X * (1057 / 500 + X * (637 / 125 - X * (343 / 125)))) := mul_nonneg X0 (by linarith)
      have h4 : 0 < X * (3 / 20 + X * (243 / 50 - X * (1057 / 500 + X * (637 / 125 - X * (343 / 125))))) := mul_pos X00 (by linarith)
      linarith
    linarith
  · by_contra h
    push Not at h
    have l1 : 1 + k ≤ l := by linarith
    have l2 : (1 + k) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) l1 2
    have g : 1 / 2 * (1 + k) ^ 2 * (1 / 2 * ((1 + k) + 1) + (1 - k)) ≤ S * l ^ 2 * (S * (l + 1) + 2 * a) := by
      have : 0 ≤ 1 - k := by linarith
      gcongr
    rw [cub] at g
    nlinarith

/-- From how far out light passes to how far apart the two inner zeros are. -/
theorem Turns.gap : S ^ 5 * (n - m) ^ 2 * (m + l) ^ 2 * (n + l) ^ 2 = 4 * (β * (β + 3 * √3 * r)) * (S + 2 * a + 3 * c) := by
  obtain ⟨_, _, _, p4, p5⟩ := T.places
  obtain ⟨q0, q2, _, _⟩ := root_three
  have t1 : S + 2 * a - 3 * (c / 2 + √3 / 2 * r) = β := by linarith [T.bS]
  have t2 : S + 2 * a - 3 * (c / 2 - √3 / 2 * r) = β + 3 * √3 * r := by linarith [T.bS]
  have e1 : S + 2 * a = S * (n + m - l) := by linarith [T.sum]
  have rc := T.rc
  have ac := T.ac
  have left : 4 * (β * (β + 3 * √3 * r)) * (S + 2 * a + 3 * c) = 4 * (S + 2 * a) ^ 3 - 27 * S := by
    rw [← t2, ← t1]
    generalize ht : S + 2 * a = t
    have : S = t - (4 * c ^ 3 - 3 * c) := by linarith
    rw [this]
    linear_combination (-(9 * r ^ 2 * (3 * c + t))) * q2 - 27 * (3 * c + t) * rc
  have disc : (n - m) ^ 2 * (m + l) ^ 2 * (n + l) ^ 2 = 4 * (n + m - l) ^ 3 * (m * n * l) - 27 * (m * n * l) ^ 2 := by
    linear_combination (l ^ 3 * m + l ^ 3 * n + 2 * l ^ 2 * m ^ 2 - 15 * l ^ 2 * m * n + 2 * l ^ 2 * n ^ 2 + l * m ^ 3 + 15 * l * m ^ 2 * n + 15 * l * m * n ^ 2 + l * n ^ 3 -
      m ^ 3 * n + 2 * m ^ 2 * n ^ 2 - m * n ^ 3) * T.flat
  rw [left, e1, mul_assoc, mul_assoc, ← mul_assoc ((n - m) ^ 2), disc]
  linear_combination (4 * S ^ 3 * (n + m - l) ^ 3 - 27 * S * (S ^ 2 * (m * n * l) + 1)) * T.prod

/-- Everything small that the way has in it is no more than some times `β + k`. -/
theorem Turns.small : n - m ≤ 2.8 * (β + k) ∧ s ≤ 4.1 * (β + k) := by
  obtain ⟨z1, S1, S2, S3⟩ := T.sizes
  obtain ⟨a1, a2⟩ := T.about_a
  obtain ⟨h1, h2, h3, h4⟩ := T.angle
  obtain ⟨l1, l2⟩ := abs_le.mp T.about_l
  obtain ⟨q0, q2, lo, hi⟩ := root_three
  have k0 := T.k0
  have k1 := T.k1
  have b0 := T.b0
  have r0 := T.r0
  have mn := T.mn
  have ms := T.ms
  have s0 := T.s0
  have s1 := T.s1
  have S0 := T.S0
  have a0 := T.a0
  have ρ0 : 0 < n - m := by linarith
  have qr : √3 * r ≤ 1.7321 * r := by gcongr
  have ml : 2.985 ≤ m + l := by linarith
  have nl : 2.985 ≤ n + l := by linarith
  have gap := T.gap
  have rho : n - m ≤ 2.71 * (β + 0.87 * k) := by
    refine (sq_le_sq₀ ρ0.le (by positivity)).mp ?_
    have g1 : (1 / 2) ^ 5 * (n - m) ^ 2 * 2.985 ^ 2 * 2.985 ^ 2 ≤ S ^ 5 * (n - m) ^ 2 * (m + l) ^ 2 * (n + l) ^ 2 := by gcongr
    have g2 : 4 * (β * (β + 3 * √3 * r)) * (S + 2 * a + 3 * c) ≤ 4 * (β * (β + 3 * √3 * r)) * 4.504 := by
      gcongr
      linarith
    have g3 : β * (β + 3 * √3 * r) ≤ (β + 0.87 * k) ^ 2 := by
      have : 3 * √3 * r ≤ 1.74 * k := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this b0.le, sq_nonneg k]
    have g4 : (1 / 2 : ℝ) ^ 5 * (n - m) ^ 2 * 2.985 ^ 2 * 2.985 ^ 2 = (1 / 2) ^ 5 * 2.985 ^ 4 * (n - m) ^ 2 := by ring
    rw [gap, g4] at g1
    have sq : 0 ≤ (β + 0.87 * k) ^ 2 := by positivity
    norm_num at g1
    nlinarith
  refine ⟨by linarith, ?_⟩
  have i1 : 2 - 4 * (S - 1 / 2) ≤ 1 / S := by
    rw [le_div_iff₀ S0]
    nlinarith [sq_nonneg (S - 1 / 2)]
  have i2 : n + m - l - 1 = 2 * a * (1 / S) := by rw [T.sum]; field_simp
  have i3 : (1 - 0.51 * k ^ 2) * (2 - 4 * (S - 1 / 2)) ≤ 2 * a * (1 / S) := by
    have : 0 ≤ 2 - 4 * (S - 1 / 2) := by linarith
    gcongr
  have k2 : k ^ 2 ≤ 1 / 1000 * k := by nlinarith
  nlinarith

/-- A number that the gap between the two zeros hangs on only through how far outside of the edge light passes. -/
theorem Turns.horizon {u : ℝ} (hu : a ^ 2 * u ^ 2 = u - 1) : (1 + a / S - u) ^ 2 = a ^ 2 * ((u - m) * (u - n) * (u + l)) := by
  have S0 := T.S0
  have U : S ^ 2 * ((u - m) * (u - n) * (u + l)) = S ^ 2 * u ^ 3 - (S ^ 2 + 2 * a * S) * u ^ 2 + 1 := by
    linear_combination S * u ^ 2 * T.sum + T.prod - S ^ 2 * u * T.flat
  have V : S ^ 2 * (1 + a / S - u) ^ 2 = S ^ 2 * (a ^ 2 * ((u - m) * (u - n) * (u + l))) := by
    have : S * (1 + a / S - u) = S + a - S * u := by field_simp
    rw [← mul_pow, this]
    linear_combination -a ^ 2 * U - (S ^ 2 * u - S ^ 2 - 2 * a * S) * hu
  exact mul_left_cancel₀ (by positivity) V

theorem Turns.up : a ^ 2 * (2 / (1 + k)) ^ 2 = 2 / (1 + k) - 1 ∧ a ^ 2 * (2 / (1 - k)) ^ 2 = 2 / (1 - k) - 1 := by
  have k0 := T.k0
  have k1 := T.k1
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  have ak := T.ak
  constructor
  · field_simp
    linear_combination ak
  · field_simp
    linear_combination ak

/-- What light does near a horizon is nothing where the edge of the dark is, and how it grows from there. -/
theorem Turns.grows {t u : ℝ} (t0 : 0 < t) (ht : 4 * t ^ 3 = 3 * t - 2 * a) (hu : a ^ 2 * u ^ 2 = u - 1) (u1 : 1.9 ≤ u)
    (sign : (0 < u - 1 / (2 * t ^ 2) ∧ 1 / 2 + 3 / (8 * t ^ 2) - u < 0) ∨ (u - 1 / (2 * t ^ 2) < 0 ∧ 0 < 1 / 2 + 3 / (8 * t ^ 2) - u)) :
    u - (m + n) / 2 + (1 + a / S - u) * (1 / (a * √(u + l))) = (S - 4 * t ^ 3) * slope a S l t u := by
  have a0 := T.a0
  have S0 := T.S0
  have l0 := T.l0
  have e2 : √(u + l) ^ 2 = u + l := sq_sqrt (by linarith)
  have e0 : 0 < √(u + l) := sqrt_pos.mpr (by linarith)
  have j0 : 0 < 1 / (4 * t ^ 2) := by positivity
  have f2 : √(u + 1 / (4 * t ^ 2)) ^ 2 = u + 1 / (4 * t ^ 2) := sq_sqrt (by linarith)
  have f0 : 0 < √(u + 1 / (4 * t ^ 2)) := sqrt_pos.mpr (by linarith)
  have E0 : 0 < 4 * t ^ 3 := by positivity
  have half : a = (3 * t - 4 * t ^ 3) / 2 := by linarith
  have aE : a * (1 / (4 * t ^ 3)) = 3 / (8 * t ^ 2) - 1 / 2 := by rw [half]; field_simp; ring
  -- at the edge itself
  have crit : 1 + a * (1 / (4 * t ^ 3)) - u = -(a * √(u + 1 / (4 * t ^ 2)) * (u - 1 / (2 * t ^ 2))) := by
    have sq : (1 + a * (1 / (4 * t ^ 3)) - u) ^ 2 = (a * √(u + 1 / (4 * t ^ 2)) * (u - 1 / (2 * t ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, f2]
      have h1 : 4 * t ^ 3 * (1 + a * (1 / (4 * t ^ 3)) - u) = 4 * t ^ 3 + a - 4 * t ^ 3 * u := by field_simp
      have U : (4 * t ^ 3) ^ 2 * ((u + 1 / (4 * t ^ 2)) * (u - 1 / (2 * t ^ 2)) ^ 2) = (4 * t ^ 3) ^ 2 * u ^ 3 - ((4 * t ^ 3) ^ 2 + 2 * a * (4 * t ^ 3)) * u ^ 2 + 1 := by
        rw [half]; field_simp; ring
      have V : (4 * t ^ 3) ^ 2 * (1 + a * (1 / (4 * t ^ 3)) - u) ^ 2 = (4 * t ^ 3) ^ 2 * (a ^ 2 * (u + 1 / (4 * t ^ 2)) * (u - 1 / (2 * t ^ 2)) ^ 2) := by
        rw [← mul_pow, h1]
        linear_combination -a ^ 2 * U - ((4 * t ^ 3) ^ 2 * u - (4 * t ^ 3) ^ 2 - 2 * a * (4 * t ^ 3)) * hu
      exact mul_left_cancel₀ (by positivity) V
    have af := mul_pos a0 f0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
    · rcases sign with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have := mul_pos af s1
        rw [← h, aE] at this
        linarith
      · have := mul_neg_of_pos_of_neg af s1
        rw [← h, aE] at this
        linarith
    · exact h
  have den : 0 < 4 * t ^ 3 * (4 * t ^ 3) * (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))) + (4 * t ^ 3 * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) * (l + 1 / (4 * t ^ 2)) := by
    positivity
  have cub0 : (4 * t ^ 3) ^ 2 * (1 / (4 * t ^ 2)) ^ 3 + ((4 * t ^ 3) ^ 2 + 2 * a * (4 * t ^ 3)) * (1 / (4 * t ^ 2)) ^ 2 = 1 := by rw [half]; field_simp; ring
  have mnl : (m + n) / 2 = (1 + 2 * (a * (1 / S)) + l) / 2 := by
    have : n + m - l - 1 = 2 * (a * (1 / S)) := by rw [← mul_assoc, T.sum]; field_simp
    linarith
  have crit2 : (1 + a * (1 / (4 * t ^ 3)) + -u) * (1 / (a * √(u + 1 / (4 * t ^ 2)))) = 1 / (2 * t ^ 2) - u := by
    rw [← sub_eq_add_neg, crit]; field_simp; ring
  have uc : 1 / (2 * t ^ 2) = (1 + 2 * (a * (1 / (4 * t ^ 3))) + 1 / (4 * t ^ 2)) / 2 := by rw [aE]; field_simp; ring
  have dS : a * (1 / S) - a * (1 / (4 * t ^ 3)) = -((S - 4 * t ^ 3) * (a * (1 / (S * (4 * t ^ 3))))) := by field_simp; ring
  have dl : l - 1 / (4 * t ^ 2) = -((S - 4 * t ^ 3) * (l ^ 2 * ((S + 4 * t ^ 3) * (1 + l) + 2 * a) *
      (1 / (4 * t ^ 3 * (4 * t ^ 3) * (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))) + (4 * t ^ 3 * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) * (l + 1 / (4 * t ^ 2)))))) := by
    have := T.cubic
    generalize 1 / (4 * t ^ 2) = L at *
    generalize 4 * t ^ 3 = E at *
    rw [mul_one_div, ← mul_div_assoc, ← neg_div, eq_div_iff den.ne']
    linear_combination this - cub0
  have dg : 1 / (a * √(u + l)) - 1 / (a * √(u + 1 / (4 * t ^ 2))) = -((l - 1 / (4 * t ^ 2)) * (1 / (a * √(u + l) * (√(u + 1 / (4 * t ^ 2)) * (√(u + l) + √(u + 1 / (4 * t ^ 2))))))) := by
    have : l - 1 / (4 * t ^ 2) = √(u + l) ^ 2 - √(u + 1 / (4 * t ^ 2)) ^ 2 := by rw [e2, f2]; ring
    rw [this]
    generalize √(u + l) = e at *
    generalize √(u + 1 / (4 * t ^ 2)) = f at *
    field_simp
    ring
  unfold slope
  rw [mnl, show a / S = a * (1 / S) by ring]
  generalize a * (1 / S) = y at *
  generalize a * (1 / (S * (4 * t ^ 3))) = Y at *
  generalize a * (1 / (4 * t ^ 3)) = y₀ at *
  generalize 1 / (2 * t ^ 2) = uc at *
  generalize l ^ 2 * ((S + 4 * t ^ 3) * (1 + l) + 2 * a) * (1 / (4 * t ^ 3 * (4 * t ^ 3) * (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))) +
    (4 * t ^ 3 * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) * (l + 1 / (4 * t ^ 2)))) = Z at *
  generalize 1 / (a * √(u + l) * (√(u + 1 / (4 * t ^ 2)) * (√(u + l) + √(u + 1 / (4 * t ^ 2))))) = W at *
  generalize 1 / (a * √(u + l)) = G at *
  generalize 1 / (a * √(u + 1 / (4 * t ^ 2))) = G₀ at *
  generalize 1 / (4 * t ^ 2) = L at *
  linear_combination (G - 1) * dS + (-(1 / 2) - (1 + y₀ - u) * W) * dl + (1 + y₀ - u) * dg + crit2 + uc

end

/-! Each horizon. -/

/-- `∫ 2 P / ((y² + p) √(y² + ρ))`, for `P² = p (p - ρ)`. -/
noncomputable def reach (p ρ P y : ℝ) : ℝ := log (p * √(y ^ 2 + ρ) + P * y) - log (p * √(y ^ 2 + ρ) - P * y)

structure Pole (p ρ P : ℝ) : Prop where
  p0 : 0 < p
  ρ0 : 0 < ρ
  sq : P ^ 2 = p * (p - ρ)

section
variable {p ρ P : ℝ} (H : Pole p ρ P)
include H

theorem Pole.lt : |P| < p := by
  have := H.p0
  refine abs_lt_of_sq_lt_sq ?_ this.le
  rw [H.sq]
  nlinarith [mul_pos H.p0 H.ρ0]

theorem Pole.two (y : ℝ) : 0 < p * √(y ^ 2 + ρ) + P * y ∧ 0 < p * √(y ^ 2 + ρ) - P * y := by
  have p0 := H.p0
  have ρ0 := H.ρ0
  have s2 : √(y ^ 2 + ρ) ^ 2 = y ^ 2 + ρ := sq_sqrt (by positivity)
  have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr (by positivity)
  have : |P * y| < p * √(y ^ 2 + ρ) := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, s2, H.sq]
    have : 0 < p * ρ * (y ^ 2 + p) := by positivity
    nlinarith
  obtain ⟨h1, h2⟩ := abs_lt.mp this
  constructor <;> linarith

theorem Pole.deriv (y : ℝ) : HasDerivAt (reach p ρ P) (2 * P / ((y ^ 2 + p) * √(y ^ 2 + ρ))) y := by
  have p0 := H.p0
  have ρ0 := H.ρ0
  have r0 : 0 < y ^ 2 + ρ := by positivity
  have s0 : 0 < √(y ^ 2 + ρ) := sqrt_pos.mpr r0
  have s2 : √(y ^ 2 + ρ) ^ 2 = y ^ 2 + ρ := sq_sqrt r0.le
  have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hs : HasDerivAt (fun y : ℝ => √(y ^ 2 + ρ)) (2 * y / (2 * √(y ^ 2 + ρ))) y := (sq.add_const ρ).sqrt r0.ne'
  obtain ⟨h1, h2⟩ := H.two y
  have hl : HasDerivAt (fun y : ℝ => P * y) P y := by simpa using (hasDerivAt_id y).const_mul P
  have c1 : HasDerivAt (fun y => p * √(y ^ 2 + ρ) + P * y) (p * (2 * y / (2 * √(y ^ 2 + ρ))) + P) y := (hs.const_mul p).add hl
  have c2 : HasDerivAt (fun y => p * √(y ^ 2 + ρ) - P * y) (p * (2 * y / (2 * √(y ^ 2 + ρ))) - P) y := (hs.const_mul p).sub hl
  refine ((c1.log h1.ne').sub (c2.log h2.ne')).congr_deriv ?_
  have key : (p * √(y ^ 2 + ρ) + P * y) * (p * √(y ^ 2 + ρ) - P * y) = p * ρ * (y ^ 2 + p) := by
    linear_combination p ^ 2 * s2 - y ^ 2 * H.sq
  have a0 : 0 < y ^ 2 + p := by positivity
  have i0 : 2 * y / (2 * √(y ^ 2 + ρ)) = y * (1 / √(y ^ 2 + ρ)) := by field_simp
  have i1 : √(y ^ 2 + ρ) = 1 / √(y ^ 2 + ρ) * (y ^ 2 + ρ) := by rw [one_div_mul_eq_div, eq_div_iff s0.ne', ← pow_two, s2]
  rw [div_sub_div _ _ h1.ne' h2.ne', key, i0]
  have num : (p * (y * (1 / √(y ^ 2 + ρ))) + P) * (p * √(y ^ 2 + ρ) - P * y) - (p * √(y ^ 2 + ρ) + P * y) * (p * (y * (1 / √(y ^ 2 + ρ))) - P) =
      2 * P * p * ρ * (1 / √(y ^ 2 + ρ)) := by
    generalize 1 / √(y ^ 2 + ρ) = i at *
    generalize √(y ^ 2 + ρ) = e at *
    linear_combination 2 * P * p * i1
  rw [num]
  field_simp

omit H in
theorem Pole.zero : reach p ρ P 0 = 0 := by simp [reach]

theorem Pole.tends : Tendsto (reach p ρ P) atTop (𝓝 (log (p + P) - log (p - P))) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp H.lt
  have c : ContinuousAt (fun x : ℝ => log (p * √(1 + ρ * x) + P) - log (p * √(1 + ρ * x) - P)) 0 := by
    have c1 : ContinuousAt (fun x : ℝ => p * √(1 + ρ * x) + P) 0 := by fun_prop
    have c2 : ContinuousAt (fun x : ℝ => p * √(1 + ρ * x) - P) 0 := by fun_prop
    refine (c1.log ?_).sub (c2.log ?_)
    · simp only [mul_zero, add_zero, sqrt_one, mul_one]; linarith
    · simp only [mul_zero, add_zero, sqrt_one, mul_one]; linarith
  have t : Tendsto (fun y : ℝ => (y ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h := c.tendsto.comp t
  simp only [mul_zero, add_zero, sqrt_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have r : √(y ^ 2 + ρ) = y * √(1 + ρ * (y ^ 2)⁻¹) := by
    rw [show y ^ 2 + ρ = y ^ 2 * (1 + ρ * (y ^ 2)⁻¹) by field_simp, sqrt_mul (by positivity), sqrt_sq hy.le]
  obtain ⟨q1, q2⟩ := H.two y
  have e1 : p * √(y ^ 2 + ρ) + P * y = y * (p * √(1 + ρ * (y ^ 2)⁻¹) + P) := by rw [r]; ring
  have e2 : p * √(y ^ 2 + ρ) - P * y = y * (p * √(1 + ρ * (y ^ 2)⁻¹) - P) := by rw [r]; ring
  rw [e1] at q1
  rw [e2] at q2
  have n1 := (mul_pos_iff_of_pos_left hy).mp q1
  have n2 := (mul_pos_iff_of_pos_left hy).mp q2
  simp only [Function.comp, reach]
  rw [e1, e2, log_mul hy.ne' n1.ne', log_mul hy.ne' n2.ne']
  ring

end

/-- The three parts, before they are summed. -/
theorem three_parts {C p q w x x' e : ℝ} (x0 : 0 < x) (x1 : 0 < x') (e0 : 0 < e) (hp : x ^ 2 - e ^ 2 = w + p) (hq : x' ^ 2 - e ^ 2 = w + q) (p0 : 0 < w + p)
    (pq : p < q) : ((C - p) / x / (w + p) + (q - C) / x' / (w + q)) / (q - p) + 1 / (x * x' * (x + x')) +
      (w + C) * ((x + x' + e) / (x * x' * e * (x + x') * (x + e) * (x' + e))) = (w + C) / ((w + p) * (w + q) * e) := by
  have h1 : x - e ≠ 0 := fun h => by
    have : x ^ 2 - e ^ 2 = 0 := by linear_combination (x + e) * h
    linarith
  have h2 : x' - e ≠ 0 := fun h => by
    have : x' ^ 2 - e ^ 2 = 0 := by linear_combination (x' + e) * h
    linarith
  have h3 : x' - x ≠ 0 := fun h => by
    have : x' ^ 2 - x ^ 2 = 0 := by linear_combination (x' + x) * h
    linarith
  have e1 : w + p = (x - e) * (x + e) := by rw [← hp]; ring
  have e2 : w + q = (x' - e) * (x' + e) := by rw [← hq]; ring
  have e3 : q - p = (x' - x) * (x' + x) := by linear_combination hp - hq
  have e4 : C - p = w + C - (x - e) * (x + e) := by linear_combination -e1
  have e5 : q - C = (x' - e) * (x' + e) - (w + C) := by linear_combination e2
  rw [e1, e2, e3, e4, e5]
  generalize w + C = D
  field_simp
  ring

/-- The first of them, put together. -/
theorem first_part {C p q w x x' : ℝ} (x0 : 0 < x) (x1 : 0 < x') (hx : x' ^ 2 - x ^ 2 = q - p) (p0 : 0 < w + p) (q0 : 0 < w + q) (pq : p < q) :
    ((C - p) / x / (w + p) + (q - C) / x' / (w + q)) / (q - p) =
      ((1 / x - (q - C) * (1 / (x * x' * (x + x')))) * w + (C / x - p * (q - C) * (1 / (x * x' * (x + x'))))) / ((w + p) * (w + q)) := by
  have h3 : x' - x ≠ 0 := fun h => by
    have : x' ^ 2 - x ^ 2 = 0 := by linear_combination (x' + x) * h
    linarith
  have e3 : q - p = (x' - x) * (x' + x) := by linear_combination -hx
  have e1 : w + q = w + p + (x' - x) * (x' + x) := by linear_combination -hx
  have e2 : q - C = p - C + (x' - x) * (x' + x) := by linear_combination -hx
  have q0' := q0
  rw [e1] at q0'
  rw [e3, e1, e2]
  field_simp
  ring

end BlackHole.Between
