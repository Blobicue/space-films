import BlackHole.Twin

/-!
The one number of the second term of the light-ring law that hangs on the hole itself: `8 √3 / 9`, out of the two slopes `slope_pair`.
-/

namespace BlackHole.Between

open Real

/-- How steeply what light does near the horizon at `u` grows with how far outside of the edge of the dark it passes, from the light that circles at `1 / (4 t²)`. -/
noncomputable def slope (a S l t u : ℝ) : ℝ :=
  a * (1 / (S * (4 * t ^ 3))) * (1 + -(1 / (a * √(u + l)))) +
    l ^ 2 * ((S + 4 * t ^ 3) * (1 + l) + 2 * a) *
      (1 / ((4 * t ^ 3) * (4 * t ^ 3) * (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))) + ((4 * t ^ 3) * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) * (l + 1 / (4 * t ^ 2)))) *
      (1 / 2 + (1 + a * (1 / (4 * t ^ 3)) + -u) * (1 / (a * √(u + l) * (√(u + 1 / (4 * t ^ 2)) * (√(u + l) + √(u + 1 / (4 * t ^ 2)))))))

set_option maxHeartbeats 2000000 in
-- One long count: each step is short, all of them together are not.
theorem slope_pair {z r a S l t t' u u' : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 200) (r0 : 0 ≤ r)
    (ha : |a - 1 / 2| ≤ 1 / 100 * z) (hS : |S - 1 / 2| ≤ 1 * z) (hl : |l - 1| ≤ 7 / 5 * z)
    (ht : Twin (3 / 10) 0 z r (1 / 2) (-(√3 / 2)) t t') (hu : Twin (21 / 10) (1 / 10) z r 2 (-6) u u') :
    Twin 12 425 z r (8 / 3 - 4 / √3) (8 * √3 / 3 * (8 / 3 - 4 / √3)) (slope a S l t u) (slope a S l t' u') := by
  have q0 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have q2 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have q3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, q2]
  have qi : 1 / √3 = √3 / 3 := by rw [div_eq_div_iff q0.ne' (by norm_num)]; linarith
  have lo : 1.732 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have hi : √3 ≤ 1.7321 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have Ta : Twin (1 / 100) 0 z r (1 / 2) 0 a a := Twin.same z0 z1 r0 (by norm_num) ha
  have TS : Twin 1 0 z r (1 / 2) 0 S S := Twin.same z0 z1 r0 (by norm_num) hS
  have Tl : Twin (7 / 5) 0 z r 1 0 l l := Twin.same z0 z1 r0 (by norm_num) hl
  have b (x y : ℝ) (h1 : -y ≤ x) (h2 : x ≤ y) : |x| ≤ y := abs_le.mpr ⟨h1, h2⟩
  -- `t²`, `t³`, `1 / (4 t²)`
  have T2 : Twin (31 / 100) (21 / 20) z r (1 / 4) (-(√3 / 2)) (t ^ 2) (t' ^ 2) := by
    have h := ht.mul ht (M₀ := 1 / 2) (M₁ := 0.867) (M₀' := 1 / 2) (M₁' := 0.867) (Cₐ := 31 / 100) (C_b := 21 / 20) (F₀ := 1 / 4) (F₁ := -(√3 / 2))
      (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith))
      (by norm_num) (by norm_num) (by norm_num) (by ring)
    simpa only [← pow_two] using h
  have T3 : Twin (24 / 100) (8 / 5) z r (1 / 8) (-(3 * √3 / 8)) (t ^ 3) (t' ^ 3) := by
    have h := T2.mul ht (M₀ := 1 / 4) (M₁ := 0.867) (M₀' := 1 / 2) (M₁' := 0.867) (Cₐ := 24 / 100) (C_b := 8 / 5) (F₀ := 1 / 8) (F₁ := -(3 * √3 / 8))
      (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith))
      (by norm_num) (by norm_num) (by norm_num) (by ring)
    simpa only [← pow_succ] using h
  have E : Twin (96 / 100) (32 / 5) z r (1 / 2) (-(3 * √3 / 2)) (4 * t ^ 3) (4 * t' ^ 3) := T3.times (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have C4 : Twin (124 / 100) (21 / 5) z r 1 (-(2 * √3)) (4 * t ^ 2) (4 * t' ^ 2) := T2.times (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have C : Twin (13 / 10) 23 z r 1 (2 * √3) (1 / (4 * t ^ 2)) (1 / (4 * t' ^ 2)) :=
    C4.inv (L := 0.99) (M₁ := 3.465) (by norm_num) (by norm_num) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  -- the two roots
  have Q1 : Twin (7 / 2) (1 / 10) z r 3 (-6) (u + l) (u' + l) := hu.add Tl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Q2 : Twin (17 / 5) (231 / 10) z r 3 (-6 + 2 * √3) (u + 1 / (4 * t ^ 2)) (u' + 1 / (4 * t' ^ 2)) := hu.add C (by norm_num) (by norm_num) (by norm_num) rfl
  have e : Twin (51 / 50) (21 / 10) z r √3 (-√3) √(u + l) √(u' + l) :=
    Q1.root (L := 1.72) (M₁ := 6) (by norm_num) (by norm_num) (b _ _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) q0 q2 (by linear_combination -2 * q2)
  have e' : Twin 1 8 z r √3 (1 - √3) √(u + 1 / (4 * t ^ 2)) √(u' + 1 / (4 * t' ^ 2)) :=
    Q2.root (L := 1.72) (M₁ := 2.6) (by norm_num) (by norm_num) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) q0 q2 (by linear_combination -2 * q2)
  -- the first half
  have ae : Twin (53 / 100) (11 / 10) z r (√3 / 2) (-(√3 / 2)) (a * √(u + l)) (a * √(u' + l)) :=
    Ta.mul e (M₀ := 1 / 2) (M₁ := 0) (M₀' := 1.7321) (M₁' := 1.7321) (b _ _ (by norm_num) (by norm_num)) (by simp) (b _ _ (by linarith) (by linarith))
      (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by ring) (by ring)
  have g : Twin (3 / 4) (22 / 5) z r (2 * √3 / 3) (2 * √3 / 3) (1 / (a * √(u + l))) (1 / (a * √(u' + l))) :=
    ae.inv (L := 0.863) (M₁ := 0.8661) (by norm_num) (by linarith) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by linear_combination q2 / 3)
      (by linear_combination (-(2 * √3) / 9) * q2)
  have g' : Twin (3 / 4) (22 / 5) z r (1 - 2 * √3 / 3) (-(2 * √3 / 3)) (1 + -(1 / (a * √(u + l)))) (1 + -(1 / (a * √(u' + l)))) := g.neg.plus 1 (by ring)
  have SE : Twin 1 (43 / 5) z r (1 / 4) (-(3 * √3 / 4)) (S * (4 * t ^ 3)) (S * (4 * t' ^ 3)) :=
    TS.mul E (M₀ := 1 / 2) (M₁ := 0) (M₀' := 1 / 2) (M₁' := 2.5982) (b _ _ (by norm_num) (by norm_num)) (by simp) (b _ _ (by norm_num) (by norm_num))
      (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have SI : Twin 17 510 z r 4 (12 * √3) (1 / (S * (4 * t ^ 3))) (1 / (S * (4 * t' ^ 3))) :=
    SE.inv (L := 0.245) (M₁ := 1.2991) (by norm_num) (by norm_num) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have aSI : Twin (87 / 10) 257 z r 2 (6 * √3) (a * (1 / (S * (4 * t ^ 3)))) (a * (1 / (S * (4 * t' ^ 3)))) :=
    Ta.mul SI (M₀ := 1 / 2) (M₁ := 0) (M₀' := 4) (M₁' := 20.7852) (b _ _ (by norm_num) (by norm_num)) (by simp) (b _ _ (by norm_num) (by norm_num))
      (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have H1 : Twin 3 88 z r (2 - 4 * √3 / 3) (6 * √3 - 12 - 4 * √3 / 3) (a * (1 / (S * (4 * t ^ 3))) * (1 + -(1 / (a * √(u + l)))))
      (a * (1 / (S * (4 * t' ^ 3))) * (1 + -(1 / (a * √(u' + l))))) :=
    aSI.mul g' (M₀ := 2) (M₁ := 10.3926) (M₀' := 0.1548) (M₁' := 1.1548) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith))
      (b _ _ (by linarith) (by linarith)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by ring) (by linear_combination -4 * q2)
  -- above, in the second half
  have l2 : Twin (71 / 25) 0 z r 1 0 (l ^ 2) (l ^ 2) := by
    have h := Tl.mul Tl (M₀ := 1) (M₁ := 0) (M₀' := 1) (M₁' := 0) (Cₐ := 71 / 25) (C_b := 0) (F₀ := 1) (F₁ := 0) (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa only [← pow_two] using h
  have SP : Twin (49 / 25) (32 / 5) z r 1 (-(3 * √3 / 2)) (S + 4 * t ^ 3) (S + 4 * t' ^ 3) := TS.add E (by norm_num) (by norm_num) (by norm_num) (by ring)
  have L1 : Twin (7 / 5) 0 z r 2 0 (1 + l) (1 + l) := Tl.plus 1 (by norm_num)
  have a2 : Twin (1 / 50) 0 z r 1 0 (2 * a) (2 * a) := Ta.times (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have U1 : Twin (27 / 5) (41 / 2) z r 2 (-(3 * √3)) ((S + 4 * t ^ 3) * (1 + l)) ((S + 4 * t' ^ 3) * (1 + l)) :=
    SP.mul L1 (M₀ := 1) (M₁ := 2.5982) (M₀' := 2) (M₁' := 0) (by simp) (b _ _ (by linarith) (by linarith)) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have U2 : Twin (271 / 50) (41 / 2) z r 3 (-(3 * √3)) ((S + 4 * t ^ 3) * (1 + l) + 2 * a) ((S + 4 * t' ^ 3) * (1 + l) + 2 * a) :=
    U1.add a2 (by norm_num) (by norm_num) (by norm_num) (by ring)
  have U : Twin (71 / 5) 52 z r 3 (-(3 * √3)) (l ^ 2 * ((S + 4 * t ^ 3) * (1 + l) + 2 * a)) (l ^ 2 * ((S + 4 * t' ^ 3) * (1 + l) + 2 * a)) :=
    l2.mul U2 (M₀ := 1) (M₁ := 0) (M₀' := 3) (M₁' := 5.1963) (by simp) (by simp) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
  -- below
  have E2 : Twin (49 / 50) (33 / 2) z r (1 / 4) (-(3 * √3 / 2)) (4 * t ^ 3 * (4 * t ^ 3)) (4 * t' ^ 3 * (4 * t' ^ 3)) :=
    E.mul E (M₀ := 1 / 2) (M₁ := 2.5982) (M₀' := 1 / 2) (M₁' := 2.5982) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith))
      (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have lC : Twin (68 / 25) (331 / 10) z r 1 (2 * √3) (l * (1 / (4 * t ^ 2))) (l * (1 / (4 * t' ^ 2))) :=
    Tl.mul C (M₀ := 1) (M₁ := 0) (M₀' := 1) (M₁' := 3.465) (by simp) (by simp) (by simp) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have CC : Twin (131 / 50) 65 z r 1 (4 * √3) (1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))) (1 / (4 * t' ^ 2) * (1 / (4 * t' ^ 2))) :=
    C.mul C (M₀ := 1) (M₁ := 3.465) (M₀' := 1) (M₁' := 3.465) (by simp) (b _ _ (by linarith) (by linarith)) (by simp) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
  have V1 : Twin (139 / 25) (331 / 10) z r 2 (2 * √3) (l ^ 2 + l * (1 / (4 * t ^ 2))) (l ^ 2 + l * (1 / (4 * t' ^ 2))) := l2.add lC (by norm_num) (by norm_num) (by norm_num) (by ring)
  have V2 : Twin (41 / 5) 99 z r 3 (6 * √3) (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2)))
      (l ^ 2 + l * (1 / (4 * t' ^ 2)) + 1 / (4 * t' ^ 2) * (1 / (4 * t' ^ 2))) := V1.add CC (by norm_num) (by norm_num) (by norm_num) (by ring)
  have V3 : Twin (51 / 10) 142 z r (3 / 4) (-(3 * √3)) (4 * t ^ 3 * (4 * t ^ 3) * (l ^ 2 + l * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) * (1 / (4 * t ^ 2))))
      (4 * t' ^ 3 * (4 * t' ^ 3) * (l ^ 2 + l * (1 / (4 * t' ^ 2)) + 1 / (4 * t' ^ 2) * (1 / (4 * t' ^ 2)))) :=
    E2.mul V2 (M₀ := 1 / 4) (M₁ := 2.5982) (M₀' := 3) (M₁' := 10.3926) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (b _ _ (by norm_num) (by norm_num))
      (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have W1 : Twin 1 (67 / 10) z r (1 / 2) (-(3 * √3 / 2)) (2 * a * (4 * t ^ 3)) (2 * a * (4 * t' ^ 3)) :=
    a2.mul E (M₀ := 1) (M₁ := 0) (M₀' := 1 / 2) (M₁' := 2.5982) (by simp) (by simp) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
  have W2 : Twin (99 / 50) (117 / 5) z r (3 / 4) (-(3 * √3)) (4 * t ^ 3 * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) (4 * t' ^ 3 * (4 * t' ^ 3) + 2 * a * (4 * t' ^ 3)) :=
    E2.add W1 (by norm_num) (by norm_num) (by norm_num) (by ring)
  have W3 : Twin (27 / 10) 23 z r 2 (2 * √3) (l + 1 / (4 * t ^ 2)) (l + 1 / (4 * t' ^ 2)) := Tl.add C (by norm_num) (by norm_num) (by norm_num) (by ring)
  have W : Twin (61 / 10) 109 z r (3 / 2) (-(9 * √3 / 2)) ((4 * t ^ 3 * (4 * t ^ 3) + 2 * a * (4 * t ^ 3)) * (l + 1 / (4 * t ^ 2)))
      ((4 * t' ^ 3 * (4 * t' ^ 3) + 2 * a * (4 * t' ^ 3)) * (l + 1 / (4 * t' ^ 2))) :=
    W2.mul W3 (M₀ := 3 / 4) (M₁ := 5.1963) (M₀' := 2) (M₁' := 3.465) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by simp) (b _ _ (by linarith) (by linarith))
      (by norm_num) (by norm_num) (by norm_num) (by ring)
  have D := V3.add W (Cₐ := 56 / 5) (C_b := 251) (F₀ := 9 / 4) (F₁ := -(15 * √3 / 2)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have DI := D.inv (L := 2.19) (M₁ := 12.991) (Cₐ := 47 / 20) (C_b := 109) (F₀ := 4 / 9) (F₁ := 40 * √3 / 27) (by norm_num) (by norm_num) (b _ _ (by linarith) (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by ring)
  have R := U.mul DI (M₀ := 3) (M₁ := 5.1963) (M₀' := 4 / 9) (M₁' := 2.5661) (Cₐ := 68 / 5) (C_b := 460) (F₀ := 4 / 3) (F₁ := 28 * √3 / 9) (b _ _ (by norm_num) (by norm_num))
    (b _ _ (by linarith) (by linarith)) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  -- the last bracket
  have EI : Twin 4 113 z r 2 (6 * √3) (1 / (4 * t ^ 3)) (1 / (4 * t' ^ 3)) :=
    E.inv (L := 0.495) (M₁ := 2.5982) (by norm_num) (by norm_num) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by norm_num) (by ring)
  have aEI : Twin (51 / 25) 57 z r 1 (3 * √3) (a * (1 / (4 * t ^ 3))) (a * (1 / (4 * t' ^ 3))) :=
    Ta.mul EI (M₀ := 1 / 2) (M₁ := 0) (M₀' := 2) (M₁' := 10.3926) (b _ _ (by norm_num) (by norm_num)) (by simp) (by simp) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num)
      (by norm_num) (by ring)
  have X : Twin (83 / 20) 58 z r 0 (3 * √3 + 6) (1 + a * (1 / (4 * t ^ 3)) + -u) (1 + a * (1 / (4 * t' ^ 3)) + -u') :=
    (aEI.plus 1 (F₀ := 2) (by norm_num)).add hu.neg (by norm_num) (by norm_num) (by norm_num) (by ring)
  have ee : Twin (101 / 50) (101 / 10) z r (2 * √3) (1 - 2 * √3) (√(u + l) + √(u + 1 / (4 * t ^ 2))) (√(u' + l) + √(u' + 1 / (4 * t' ^ 2))) :=
    e.add e' (by norm_num) (by norm_num) (by ring) (by ring)
  have eee : Twin 7 54 z r 6 (3 * √3 - 12) (√(u + 1 / (4 * t ^ 2)) * (√(u + l) + √(u + 1 / (4 * t ^ 2)))) (√(u' + 1 / (4 * t' ^ 2)) * (√(u' + l) + √(u' + 1 / (4 * t' ^ 2)))) :=
    e'.mul ee (M₀ := 1.7321) (M₁ := 0.7321) (M₀' := 3.4642) (M₁' := 2.4642) (b _ _ (by linarith) (by linarith)) (b _ _ (by linarith) (by linarith)) (b _ _ (by linarith) (by linarith))
      (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by linear_combination 2 * q2) (by linear_combination -4 * q2)
  have Y := ae.mul eee (M₀ := 0.8661) (M₁ := 0.8661) (M₀' := 6) (M₁' := 6.804) (Cₐ := 93 / 10) (C_b := 74) (F₀ := 3 * √3) (F₁ := 9 / 2 - 9 * √3) (b _ _ (by linarith) (by linarith))
    (b _ _ (by linarith) (by linarith)) (by simp) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by ring) (by linear_combination 3 / 2 * q2)
  have YI := Y.inv (L := 5.14) (M₁ := 11.0889) (Cₐ := 9 / 25) (C_b := 6) (F₀ := √3 / 9) (F₁ := √3 / 3 - 1 / 6) (by norm_num) (by linarith) (b _ _ (by linarith) (by linarith))
    (by norm_num) (by norm_num) (by linear_combination q2 / 3) (by linear_combination (1 / 18 - √3 / 9) * q2)
  have XY := X.mul YI (M₀ := 0) (M₁ := 11.1963) (M₀' := 0.1925) (M₁' := 0.4108) (Cₐ := 81 / 100) (C_b := 24) (F₀ := 0) (F₁ := 1 + 2 * √3 / 3) (by simp) (b _ _ (by linarith) (by linarith))
    (b _ _ (by linarith) (by linarith)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num) (by ring) (by linear_combination q2 / 3)
  have BR := XY.plus (1 / 2) (F₀ := 1 / 2) (by norm_num)
  have H2 := R.mul BR (M₀ := 4 / 3) (M₁ := 5.3888) (M₀' := 1 / 2) (M₁' := 2.1548) (Cₐ := 8) (C_b := 334) (F₀ := 2 / 3) (F₁ := 14 * √3 / 9 + 4 / 3 * (1 + 2 * √3 / 3))
    (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (b _ _ (by norm_num) (by norm_num)) (b _ _ (by linarith) (by linarith)) (by norm_num) (by norm_num)
    (by norm_num) (by ring)
  have inv4 : 4 / √3 = 4 * √3 / 3 := by rw [show 4 / √3 = 4 * (1 / √3) by ring, qi]; ring
  exact H1.add H2 (by norm_num) (by norm_num) (by rw [inv4]; ring) (by rw [inv4]; linear_combination 32 / 9 * q2)

end BlackHole.Between
