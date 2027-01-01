import Pair.Formulas

/-!
What is proved about the two black holes that become one, by itself: every statement, and nothing of the proofs. Who wants to know what is claimed needs to read only this and
`Pair/Formulas.lean`. `lake comparator`, which reads `pair.json` for it, holds the proofs in `Pair/` to it, and has them checked by programs that others wrote.

No statement here says that the program draws two holes as they are. What light does is proved of the space it is followed through, which is an approximation.
-/

namespace Pair

open Real Set

/-- What the waves take is how they come closer. -/
theorem closes {ν : ℝ} {r : ℝ → ℝ} {t r' : ℝ} (hν : 0 < ν) (h0 : 0 < r t) (hr : HasDerivAt r r' t)
    (given : HasDerivAt (fun s => -(ν / (2 * r s))) (-(32 / 5 * ν ^ 2 / r t ^ 5)) t) : r' = closing ν (r t) := by
  sorry

/-- However they came there: the fourth power of how far apart they are falls evenly, and so it is over at the latest after `lasts`. -/
theorem time_left {ν T : ℝ} {r : ℝ → ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (h0 : ∀ t ∈ Icc 0 T, 0 < r t) (hr : ∀ t ∈ Icc 0 T, HasDerivAt r (closing ν (r t)) t) :
    (∀ t ∈ Icc 0 T, r t ^ 4 = r 0 ^ 4 - 256 / 5 * ν * t) ∧ T < lasts ν (r 0) := by
  sorry

/-- And there is such a way, which lasts just as long. -/
theorem there_is {ν r₀ t : ℝ} (hν : 0 < ν) (h0 : 0 < r₀) (ht : t < lasts ν r₀) :
    HasDerivAt (fun s => √√(r₀ ^ 4 - 256 / 5 * ν * s)) (closing ν (√√(r₀ ^ 4 - 256 / 5 * ν * t))) t ∧ √√(r₀ ^ 4 - 256 / 5 * ν * 0) = r₀
      ∧ √√(r₀ ^ 4 - 256 / 5 * ν * lasts ν r₀) = 0 := by
  sorry

/-- They go round faster and faster: so the waves are heard higher and higher. -/
theorem rises {ν : ℝ} {r : ℝ → ℝ} {t : ℝ} (hν : 0 < ν) (h0 : 0 < r t) (hr : HasDerivAt r (closing ν (r t)) t) :
    HasDerivAt (fun s => pace (r s)) (96 / 5 * ν / (r t ^ 5 * √(r t))) t ∧ 0 < 96 / 5 * ν / (r t ^ 5 * √(r t)) := by
  sorry

/-- How far round they come meanwhile: what is left of it is `r² √r / (32 ν)`. -/
theorem angle_left {ν T : ℝ} {r φ : ℝ → ℝ} (hν : 0 < ν) (h0 : ∀ t ∈ Icc 0 T, 0 < r t) (hr : ∀ t ∈ Icc 0 T, HasDerivAt r (closing ν (r t)) t)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (pace (r t)) t) :
    ∀ t ∈ Icc 0 T, φ t - φ 0 = (r 0 ^ 2 * √(r 0) - r t ^ 2 * √(r t)) / (32 * ν) := by
  sorry

/-- The waves tell only one mass of the two: how fast the tone rises at a given tone goes by `m₁ m₂ / (m₁ + m₂) ^ (1/3)`, which is the
`5/3`th power of what is called the chirp mass. -/
theorem one_mass {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    m * n / (m + n) ^ 2 * (m + n) ^ (5 / 3 : ℝ) = ((m * n) ^ (3 / 5 : ℝ) / (m + n) ^ (1 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  sorry

/-- After half a round they stand as before, as the waves do not tell which is which: so there are two swings of them for each round. -/
theorem twice (r θ : ℝ) : (r * cos θ) ^ 2 = r ^ 2 / 2 + r ^ 2 / 2 * cos (2 * θ) := by
  sorry

/-- Two that do not turn leave one that is at least as heavy as this, however it turns. -/
theorem left_at_least {m n M a : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m 0 + area n 0 ≤ area M a) :
    √(m ^ 2 + n ^ 2) ≤ M := by
  sorry

/-- So they give away at most `1 - 1 / √2` of all they weigh, and less than 29.3 in 100. Only two alike could give that much. -/
theorem most_given {m n M a : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m 0 + area n 0 ≤ area M a) :
    1 - M / (m + n) ≤ 1 - 1 / √2 ∧ 1 - 1 / √2 < 0.293 ∧ (1 - M / (m + n) = 1 - 1 / √2 → m = n) := by
  sorry

/-- Two that turn may give more, as that is taken from too: but never more than half. -/
theorem most_of_any {m n M a b c : ℝ} (hm : 0 < m) (hn : 0 < n) (hM : 0 ≤ M) (hawking : area m a + area n b ≤ area M c) :
    1 - M / (m + n) ≤ 1 / 2 := by
  sorry

/-- Which way light goes, by its push, is the way that has just that push in this space: nothing is left out. -/
theorem way_right {f h : ℝ} {l k : Fin 4 → ℝ} (hl : along l l = 0) (hk : along k k = 0) (hw : whole f h (along l k) ≠ 0) (p : Fin 4 → ℝ) :
    bends f h l k (goes f h l k p) = p := by
  sorry

/-- Both in one place, each with half of it, are one hole, whatever it is like. -/
theorem one_at_last (f : ℝ) (l v : Fin 4 → ℝ) : bends (f / 2) (f / 2) l l v = bends f 0 l l v := by
  sorry

/-- Two alike that stand still, `d` apart: right between them light falls into both, one way and the other, and each does `2 / d`. Space is left there just as long
as they are more than 4 apart. -/
theorem between {d : ℝ} (hd : 0 < d) :
    along ![1, 1, 0, 0] ![1, -1, 0, 0] = -2 ∧ (0 < whole (2 / d) (2 / d) (-2) ↔ 4 < d) := by
  sorry

end Pair
