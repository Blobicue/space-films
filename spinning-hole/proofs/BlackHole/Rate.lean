import BlackHole.Law

/-!
How fast the law between the two laws closes in. `Law.lean` says that what light turns by goes to what the law says, as the hole nears the fastest and light the
edge of the dark. Here is how far apart the two are, in numbers that anyone can put in. For a hole that lacks `κ ≤ 1 / 1000` of the fastest, with the weight of
the hole as 1, take light that turns back closer than `1 + 1 / 400`, on its way between places outside of `51 / 50`, and passes `β` outside of the edge. Then what
it turns by and `log (1 + 2 √3 κ / β) / κ` are no more than `5000 log (2 / β)` apart, over the whole range at once. So each ring is where the law puts it but for a
part of `5000 (2 κ + β) log (2 / β)`, and that holds for rings far further in than before: not just while `κ T` stays under some bound, but as long as
`5000 κ log (2 / β)` is at most 1 (`how_fast`). The way there is in the units of the other files, where the weight is 1/2 and `β` half as large (`rate`).

The 5000 is no good guess of what is true. In numbers it is about 1 for light from far away to far away, and up to some 16 when it is seen from close by the
horizon. It is what comes out when each step is done the simple way.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- Two numbers within a factor of each other that is as near 1 as `q` is to 0. -/
structure Close (C q f g : ℝ) : Prop where
  C0 : 0 ≤ C
  q0 : 0 ≤ q
  w : Within (exp (C * q)) f g

namespace Close

variable {C C' q q' f g f' g' c c₀ k x : ℝ}

theorem one (h : Close C q f g) : 1 ≤ exp (C * q) := one_le_exp (mul_nonneg h.C0 h.q0)

theorem fpos (h : Close C q f g) : 0 < f := h.w.c_pos_f_pos h.one

theorem gpos (h : Close C q f g) : 0 < g := h.w.g_pos

theorem of_near (c0 : 0 ≤ c) (q0 : 0 ≤ q) (cq : c * q ≤ 1 / 2) (g0 : 0 < g) (h : |f - g| ≤ c * q * g) : Close (2 * c) q f g := by
  have p := mul_nonneg c0 q0
  refine ⟨by positivity, q0, (Within.of_near g0 p cq h).mono (by linarith) ?_⟩
  have := add_one_le_exp (2 * c * q)
  linarith

theorem mono (h : Close C q f g) (hC : C ≤ C') (hq : q ≤ q') : Close C' q' f g :=
  ⟨h.C0.trans hC, h.q0.trans hq, h.w.mono h.one (exp_le_exp.mpr (mul_le_mul hC hq h.q0 (h.C0.trans hC)))⟩

theorem mul (h : Close C q f g) (h' : Close C' q f' g') : Close (C + C') q (f * f') (g * g') := by
  refine ⟨add_nonneg h.C0 h'.C0, h.q0, ?_⟩
  rw [add_mul, exp_add]
  exact h.w.mul h.one h'.one h'.w

theorem div (h : Close C q f g) (h' : Close C' q f' g') : Close (C + C') q (f / f') (g / g') := by
  refine ⟨add_nonneg h.C0 h'.C0, h.q0, ?_⟩
  rw [add_mul, exp_add]
  exact h.w.div h.one h'.one h'.w

theorem sqrt (h : Close C q f g) : Close C q √f √g := ⟨h.C0, h.q0, h.w.sqrt h.one⟩

theorem log (h : Close C q f g) : Close C q (Real.log (1 + f)) (Real.log (1 + g)) := ⟨h.C0, h.q0, h.w.log h.one⟩

theorem add (h : Close C q f g) (h' : Close C q f' g') : Close C q (f + f') (g + g') := ⟨h.C0, h.q0, h.w.add h'.w⟩

theorem scale (k0 : 0 < k) (h : Close C q f g) : Close C q (k * f) (k * g) := by
  have a := mul_le_mul_of_nonneg_left h.w.low k0.le
  have b := mul_le_mul_of_nonneg_left h.w.up k0.le
  exact ⟨h.C0, h.q0, mul_pos k0 h.gpos, by linarith, by linarith⟩

/-- What is added may be nothing. -/
theorem add_mul (h : Close C q f g) (h' : Close C q c c₀) (x0 : 0 ≤ x) : Close C q (f + c * x) (g + c₀ * x) := by
  have a := mul_le_mul_of_nonneg_right h'.w.low x0
  have b := mul_le_mul_of_nonneg_right h'.w.up x0
  have g0 := h.gpos
  have c0 := h'.gpos
  exact ⟨h.C0, h.q0, by positivity, by linarith [h.w.low], by linarith [h.w.up]⟩

theorem apart (h : Close C q f g) (h1 : C * q ≤ 1) : |f - g| ≤ 3 * (C * q) * g := by
  have x0 : 0 ≤ C * q := mul_nonneg h.C0 h.q0
  have up := h.w.up
  have low := h.w.low
  have g0 := h.gpos
  generalize C * q = x at *
  have e3 : exp x ≤ 3 := (exp_le_exp.mpr h1).trans (by linarith [exp_one_lt_d9])
  have inv : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have n := add_one_le_exp (-x)
  have e1 : exp x ≤ 1 + 3 * x := by nlinarith [exp_pos x]
  have l : exp (-x) * g ≤ f := by
    calc exp (-x) * g ≤ exp (-x) * (exp x * f) := mul_le_mul_of_nonneg_left low (exp_pos _).le
      _ = f := by rw [← mul_assoc, inv, one_mul]
  rw [abs_le]
  constructor
  · have : (-x + 1) * g ≤ exp (-x) * g := mul_le_mul_of_nonneg_right n g0.le
    have : 0 ≤ x * g := by positivity
    linarith
  · have : exp x * g ≤ (1 + 3 * x) * g := mul_le_mul_of_nonneg_right e1 g0.le
    linarith

end Close

/-- Near enough to the fastest hole and to where light goes round it; `q` is for how near. -/
structure Here (ν s q : ℝ) : Prop where
  n0 : 0 < ν
  s0 : ν < s
  sq : s ≤ q
  q1 : q ≤ 1 / 50

section
variable {ν s q : ℝ} (H : Here ν s q)
include H

theorem Here.n1 : ν < 1 / 10 := by linarith [H.s0, H.sq, H.q1]
theorem Here.s1 : s < 1 / 10 := by linarith [H.sq, H.q1]
theorem Here.s2 : 0 < s := H.n0.trans H.s0
theorem Here.q0 : 0 < q := H.s2.trans_le H.sq

theorem Here.hole_near : 1 - s / 100 ≤ 2 * hole ν ∧ 2 * hole ν ≤ 1 ∧ 1 - 4 * hole ν ^ 2 ≤ 9 / 40 * ν ^ 2 := by
  obtain ⟨l1, l2⟩ := lack_small H.n0 H.n1
  have a0 := hole_pos H.n0 H.n1
  have n0 := H.n0
  have h1 := H.s0
  have h2 := H.sq
  have h3 := H.q1
  have A2 : 2 * hole ν ≤ 1 := by nlinarith
  have v : ν ^ 2 ≤ s * (1 / 50) := by rw [pow_two]; exact mul_le_mul h1.le (by linarith) n0.le H.s2.le
  have : 4 * hole ν ^ 2 ≤ 2 * hole ν := by nlinarith
  exact ⟨by linarith, A2, by linarith⟩

theorem Here.root_near : 0 < root ν s ∧ root ν s ≤ s := by
  obtain ⟨_, l2⟩ := lack_small H.n0 H.n1
  obtain ⟨r1, r2⟩ := root_sq H.n0 H.n1 H.s0 H.s1
  have s2 := H.s2
  refine ⟨r2, ?_⟩
  by_contra h
  push Not at h
  have : 0 ≤ (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 := mul_nonneg l2.le (sq_nonneg _)
  nlinarith

theorem Here.side_near : 1 / 2 ≤ side ν s ∧ side ν s ≤ 1 / 2 + 101 / 100 * s := by
  obtain ⟨A1, A2, _⟩ := H.hole_near
  obtain ⟨r0, r1⟩ := H.root_near
  obtain ⟨e, S0⟩ := side_eq H.n0 H.n1 H.s0 H.s1
  have S1 := (sizes H.n0 H.n1 H.s0 H.s1).2.2.2.2
  have s2 := H.s2
  have s1 := H.s1
  have m : 0 < 2 - s := by linarith
  have t1 : 2 * hole ν * (2 - s) ≤ 1 * (2 - s) := mul_le_mul_of_nonneg_right A2 m.le
  have t2 : (1 - s / 100) * (2 - s) ≤ 2 * hole ν * (2 - s) := mul_le_mul_of_nonneg_right A1 m.le
  generalize ht : 2 * hole ν * (2 - s) + root ν s = t at *
  have D1 : (2 - s) * t ≤ 4 := by nlinarith
  have D2 : 4 - 404 / 100 * s ≤ (2 - s) * t := by
    have : (2 - s) * ((1 - s / 100) * (2 - s)) ≤ (2 - s) * t := mul_le_mul_of_nonneg_left (by linarith) m.le
    nlinarith [pow_pos s2 2, pow_pos s2 3, mul_pos (pow_pos s2 2) m]
  have E1 : side ν s * ((2 - s) * t) ≤ side ν s * 4 := mul_le_mul_of_nonneg_left D1 S0.le
  have E2 : side ν s * (4 - 404 / 100 * s) ≤ side ν s * ((2 - s) * t) := mul_le_mul_of_nonneg_left D2 S0.le
  have E3 : side ν s * s ≤ 1 * s := mul_le_mul_of_nonneg_right S1 s2.le
  constructor <;> linarith

theorem Here.edge_near : 1 / 2 ≤ edge ν ∧ edge ν ≤ 1 / 2 + s := by
  have E0 := edge_pos H.n0 H.n1
  have e := edge_sq H.n0 H.n1
  have n0 := H.n0
  have n2 : ν < 1 / 50 := by linarith [H.s0, H.sq, H.q1]
  have c : 0 < 2 - ν := by linarith
  have c3 : (2 - ν) ^ 3 ≤ 8 := (pow_le_pow_left₀ c.le (by linarith : 2 - ν ≤ 2) 3).trans (by norm_num)
  constructor
  · have : edge ν ^ 2 * (2 - ν) ^ 3 ≤ edge ν ^ 2 * 8 := mul_le_mul_of_nonneg_left c3 (sq_nonneg _)
    nlinarith
  · by_contra h
    push Not at h
    have h' : 1 / 2 + ν < edge ν := by linarith [H.s0]
    have a : (1 / 2 + ν) ^ 2 ≤ edge ν ^ 2 := pow_le_pow_left₀ (by linarith) h'.le 2
    have b : (1 / 2 + ν) ^ 2 * (2 - ν) ^ 3 ≤ edge ν ^ 2 * (2 - ν) ^ 3 := mul_le_mul_of_nonneg_right a (by positivity)
    have x : (1 / 2 + ν) ^ 2 * (2 - ν) ^ 3 = 2 + 5 * ν - 5 / 2 * ν ^ 2 - 25 / 4 * ν ^ 3 + 5 * ν ^ 4 - ν ^ 5 := by ring
    have p2 : ν ^ 2 ≤ ν * (1 / 50) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left n2.le n0.le
    have p3 : ν ^ 3 ≤ ν ^ 2 := pow_le_pow_of_le_one n0.le (by linarith) (by norm_num)
    have p5 : ν ^ 5 ≤ ν ^ 2 := pow_le_pow_of_le_one n0.le (by linarith) (by norm_num)
    have p4 : 0 < ν ^ 4 := by positivity
    linarith

/-! Each piece of the way. -/

/-- What is under it all, at `p`, which is how far light is from the horizon of the fastest. -/
theorem Here.height_close {p : ℝ} (sp : s ≤ p) (pq : p ≤ q) :
    Close 8 q (p ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - p) ^ 2) (p ^ 2 - 3 / 4 * ν ^ 2) := by
  have n0 := H.n0
  have q1 := H.q1
  have s2 := H.s2
  have p0 : 0 < p := s2.trans_le sp
  have np : ν < p := H.s0.trans_le sp
  have c : 0 < 2 - ν := by linarith
  have h2 : ν ^ 2 < p ^ 2 := pow_lt_pow_left₀ np n0.le two_ne_zero
  have U : |3 / 4 - (3 - 2 * ν) / (2 * (2 - ν) ^ 3) * (2 - p) ^ 2| ≤ p := by
    have c3 : 0 < 2 * (2 - ν) ^ 3 := by positivity
    have e : 3 / 4 - (3 - 2 * ν) / (2 * (2 - ν) ^ 3) * (2 - p) ^ 2 =
        (-10 * ν + 12 * p + 9 * ν ^ 2 - 3 / 2 * ν ^ 3 - 3 * p ^ 2 - 8 * (ν * p) + 2 * (ν * p ^ 2)) / (2 * (2 - ν) ^ 3) := by
      field_simp
      ring
    have big : 7 ≤ (2 - ν) ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (49 / 25 : ℝ) ≤ 2 - ν) 3)
    rw [e, abs_div, abs_of_pos c3, div_le_iff₀ c3]
    have a0 : p * (2 * 7) ≤ p * (2 * (2 - ν) ^ 3) := by gcongr
    refine le_trans ?_ a0
    have t1 : 0 < ν * p := by positivity
    have t2 : ν * p ≤ p * (1 / 50) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) p0.le
    have t3 : p ^ 2 ≤ p * (1 / 50) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith) p0.le
    have t4 : 0 < ν ^ 2 := by positivity
    have t5 : 0 < ν ^ 3 := by positivity
    have t6 : ν ^ 3 ≤ ν ^ 2 := pow_le_pow_of_le_one n0.le (by linarith) (by norm_num)
    have t7 : 0 < ν * p ^ 2 := by positivity
    have t8 : ν * p ^ 2 ≤ 1 * p ^ 2 := by gcongr; linarith
    rw [abs_le]
    constructor <;> linarith
  refine (Close.of_near (c := 4) (by norm_num) H.q0.le (by linarith) (by nlinarith) ?_).mono (by norm_num) le_rfl
  rw [lack_sq n0 H.n1]
  have e : p ^ 2 - ν ^ 2 * ((3 - 2 * ν) / (2 * (2 - ν) ^ 3)) * (2 - p) ^ 2 - (p ^ 2 - 3 / 4 * ν ^ 2) =
      ν ^ 2 * (3 / 4 - (3 - 2 * ν) / (2 * (2 - ν) ^ 3) * (2 - p) ^ 2) := by ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg ν)]
  calc ν ^ 2 * |3 / 4 - (3 - 2 * ν) / (2 * (2 - ν) ^ 3) * (2 - p) ^ 2| ≤ ν ^ 2 * q := by gcongr; exact U.trans pq
    _ = 4 * q * (ν ^ 2 / 4) := by ring
    _ ≤ 4 * q * (p ^ 2 - 3 / 4 * ν ^ 2) := by have := H.q0; gcongr; linarith

theorem Here.root_close : Close 8 q (root ν s) (dd ν s) := by
  have h := (H.height_close le_rfl H.sq).sqrt
  obtain ⟨r1, r2⟩ := root_sq H.n0 H.n1 H.s0 H.s1
  rwa [← r1, sqrt_sq r2.le] at h

theorem Here.side_close : Close 6 q (side ν s) (1 / 2) := by
  obtain ⟨a, b⟩ := H.side_near
  have := H.sq
  have := H.q1
  have := H.s2
  refine (Close.of_near (c := 3) (by norm_num) H.q0.le (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
  rw [abs_le]
  constructor <;> linarith

theorem Here.edge_close : Close 4 q (edge ν) (1 / 2) := by
  obtain ⟨a, b⟩ := H.edge_near
  have := H.sq
  have := H.q1
  have := H.s2
  refine (Close.of_near (c := 2) (by norm_num) H.q0.le (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
  rw [abs_le]
  constructor <;> linarith

theorem Here.turn_close : Close 2 q (2 - s) 2 := by
  have := H.sq
  have := H.q1
  have := H.s2
  refine (Close.of_near (c := 1) (by norm_num) H.q0.le (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
  rw [abs_le]
  constructor <;> linarith

theorem Here.begin_close : Close 10 q (root ν s * (1 / (2 * (2 - s)))) (dd ν s * (1 / 4)) := by
  have q0 := H.q0.le
  have h : Close 2 q (1 / (2 * (2 - s))) (1 / 4) := by
    have := ((⟨le_rfl, q0, by rw [zero_mul, exp_zero]; exact ⟨one_pos, by norm_num, by norm_num⟩⟩ : Close 0 q 1 1).div (H.turn_close.scale two_pos)).mono
      (by norm_num : (0 : ℝ) + 2 ≤ 2) le_rfl
    norm_num at this ⊢
    exact this
  exact (H.root_close.mul h).mono (by norm_num) le_rfl

theorem Here.over_close {w : ℝ} (w0 : 0 ≤ w) (hw : s + w ≤ q) : Close 18 q (over_turning √(4 - 2 * ν) (s - ν) w)
    (4 * (dd ν s * (1 / 4) + 1 / 2 * w) / ((s + w) ^ 2 - 3 / 4 * ν ^ 2)) := by
  rw [over_is H.n0 H.n1 H.s0 H.s1, ← mul_one_div (root ν s)]
  exact (((H.begin_close.add_mul (H.side_close.mono (by norm_num) le_rfl) w0).scale (by norm_num)).div
    (H.height_close (by linarith) hw)).mono (by norm_num) le_rfl

theorem Here.gg_close : Close 4 q (gg ν s) (24 * (s + ν)) := by
  have n0 := H.n0
  have s2 := H.s2
  have sn := H.s0
  have sq := H.sq
  have q1 := H.q1
  refine (Close.of_near (c := 2) (by norm_num) H.q0.le (by linarith) (by positivity) ?_).mono (by norm_num) le_rfl
  have big : 48 * s * (s + ν) ≤ 2 * q * (24 * (s + ν)) := by
    have : s * (s + ν) ≤ q * (s + ν) := by gcongr
    linarith
  refine le_trans ?_ big
  have v1 : ν ^ 2 ≤ ν * s := by rw [pow_two]; gcongr
  have v2 : ν * s ≤ s ^ 2 := by rw [pow_two]; gcongr
  have v3 : 0 < ν * s * (s + ν) := by positivity
  have v4 : ν * s * (s + ν) ≤ ν * s * (1 / 10) := by gcongr; linarith
  have v5 : 0 < ν ^ 2 * s ^ 2 := by positivity
  have v6 : ν ^ 2 * s ^ 2 ≤ ν * s * (1 / 10) := by
    calc ν ^ 2 * s ^ 2 = ν * s * (ν * s) := by ring
      _ ≤ ν * s * (1 / 10) := by gcongr; nlinarith
  have v7 : 0 < ν ^ 2 := by positivity
  have v8 : 0 < ν * s := by positivity
  have v9 : 0 < s ^ 2 := by positivity
  unfold gg
  rw [abs_le]
  constructor <;> nlinarith

theorem Here.jj_close : Close 2 q (jj ν s) (2 * s) := by
  have n0 := H.n0
  have s2 := H.s2
  have sn := H.s0
  have sq := H.sq
  have q1 := H.q1
  obtain ⟨_, l2⟩ := lack_small H.n0 H.n1
  have l3 := H.hole_near.2.2
  refine (Close.of_near (c := 1) (by norm_num) H.q0.le (by linarith) (by positivity) ?_).mono (by norm_num) le_rfl
  have a : (2 - s) ^ 2 ≤ 4 := by nlinarith
  have b : (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 ≤ 9 / 40 * ν ^ 2 * 4 := mul_le_mul l3 a (sq_nonneg _) (by positivity)
  have c : 0 ≤ (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 := mul_nonneg l2.le (sq_nonneg _)
  have v : ν ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ n0.le sn.le 2
  have d : s ^ 2 ≤ q * s := by rw [pow_two]; gcongr
  unfold jj
  rw [abs_le]
  constructor <;> linarith [sq_nonneg s]

theorem Here.far_close : Close 36 q (far ν s) ((4 * dd ν s - 2 * s) / 4) := by
  have q0 := H.q0.le
  have sq := H.sq
  have q1 := H.q1
  have s2 := H.s2
  obtain ⟨A1, A2, _⟩ := H.hole_near
  have m : 0 < 2 - s := by linarith
  have c : 0 < 2 - ν := by linarith [H.s0]
  have four : Close 2 q (4 * hole ν * (2 - s)) 4 := by
    refine (Close.of_near (c := 1) (by norm_num) q0 (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
    have u : 2 * hole ν * (2 - s) ≤ 1 * (2 - s) := mul_le_mul_of_nonneg_right A2 m.le
    have l : (1 - s / 100) * (2 - s) ≤ 2 * hole ν * (2 - s) := mul_le_mul_of_nonneg_right A1 m.le
    have : 0 < s ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have low : Close 10 q (root ν s * (4 * hole ν * (2 - s)) + jj ν s) (dd ν s * 4 + 2 * s) :=
    ((H.root_close.mul four).mono (by norm_num) le_rfl).add (H.jj_close.mono (by norm_num) le_rfl)
  have z : Close 0 q (s - ν) (s - ν) := ⟨le_rfl, q0, by
    rw [zero_mul, exp_zero]
    exact ⟨sub_pos.mpr H.s0, by linarith, by linarith⟩⟩
  have k : Close 22 q (edge ν * edge ν * (side ν s * side ν s * (2 - s))) (1 / 2 * (1 / 2) * (1 / 2 * (1 / 2) * 2)) :=
    ((H.edge_close.mul H.edge_close).mul ((H.side_close.mul H.side_close).mul H.turn_close)).mono (by norm_num) le_rfl
  have all := ((k.mul (z.mul H.gg_close)).div low).mono (by norm_num : (22 : ℝ) + (0 + 4) + 10 ≤ 36) le_rfl
  have t : 0 < 2 * hole ν * (2 - s) + root ν s := by have := hole_pos H.n0 H.n1; have := H.root_near.1; positivity
  have e1 := edge_sq H.n0 H.n1
  have e2 := (side_eq H.n0 H.n1 H.s0 H.s1).1
  have f : 8 / ((2 - ν) ^ 3 * (2 - s) * (2 * hole ν * (2 - s) + root ν s) ^ 2) = edge ν * edge ν * (side ν s * side ν s * (2 - s)) := by
    rw [div_eq_iff (by positivity)]
    linear_combination -(side ν s * ((2 - s) * (2 * hole ν * (2 - s) + root ν s))) ^ 2 * e1 -
      2 * (side ν s * ((2 - s) * (2 * hole ν * (2 - s) + root ν s)) + 2) * e2
  have P := small_is H.n0 H.s0
  have d0 := P.d_pos
  have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith [H.n0, H.s0])
  have g : (4 * dd ν s - 2 * s) / 4 = 1 / 2 * (1 / 2) * (1 / 2 * (1 / 2) * 2) * ((s - ν) * (24 * (s + ν))) / (dd ν s * 4 + 2 * s) := by
    rw [eq_div_iff (by positivity)]
    linear_combination 4 * d2
  rw [far_is H.n0 H.n1 H.s0 H.s1 low.fpos, f, g]
  exact all

theorem Here.under_close {w : ℝ} (w0 : 0 ≤ w) (hw : s + w ≤ q) : Close 36 q (under_turning √(4 - 2 * ν) (s - ν) w)
    ((4 * dd ν s - 2 * s) / 4 + 3 / 4 * w) := by
  rw [under_is H.n0 H.n1 H.s0 H.s1]
  refine H.far_close.add_mul (Close.mono ?_ (by norm_num : (12 : ℝ) ≤ 36) le_rfl) w0
  have q1 := H.q1
  have s2 := H.s2
  obtain ⟨A1, A2, _⟩ := H.hole_near
  obtain ⟨S1, S2⟩ := H.side_near
  refine (Close.of_near (c := 6) (by norm_num) H.q0.le (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
  generalize side ν s = S at *
  generalize 2 * hole ν = a at *
  have S3 : S ≤ 11 / 20 := by linarith
  have x1 : S ^ 2 ≤ 1 / 3 := by nlinarith
  have x2 : 5 * S ^ 2 - S ≤ 3 / 4 + 22 / 5 * s := by
    have := mul_le_mul (by linarith : 5 * S + 3 / 2 ≤ 17 / 4) (by linarith : S - 1 / 2 ≤ 101 / 100 * s) (by linarith) (by norm_num)
    linarith [show (5 * S + 3 / 2) * (S - 1 / 2) = 5 * S ^ 2 - S - 3 / 4 by ring]
  have x3 : 1 / 4 ≤ S ^ 2 := by nlinarith
  have x4 : S ^ 2 * s ≤ 1 / 3 * s := by gcongr
  have x5 : S ^ 2 * w ≤ 1 / 3 * w := by gcongr
  have x6 : 0 ≤ S ^ 2 * s := by positivity
  have x7 : 0 ≤ S ^ 2 * w := by positivity
  have x8 : S * a ≤ S * 1 := mul_le_mul_of_nonneg_left A2 (by linarith)
  have x9 : S * (1 - s / 100) ≤ S * a := mul_le_mul_of_nonneg_left A1 (by linarith)
  have x10 : S * s ≤ 11 / 20 * s := by gcongr
  have e : S * (3 * S * (2 - s) - S - a) - S ^ 2 * w - 3 / 4 = 5 * S ^ 2 - 3 * (S ^ 2 * s) - S * a - S ^ 2 * w - 3 / 4 := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- Light close to the horizon of a nearly fastest hole, with by how much at most. -/
theorem Here.way_close {y : ℝ} (hy : s + y ^ 2 ≤ q) :
    Close 54 q (way ν s y) (2 * near s (dd ν s) (4 * dd ν s - 2 * s) y) := by
  have h := ((H.over_close (sq_nonneg y) hy).scale two_pos).div (H.under_close (sq_nonneg y) hy).sqrt
  have P := small_is H.n0 H.s0
  have e0 := P.e_pos
  have d0 := P.d_pos
  have q' := P.under_pos y
  have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith [H.n0, H.s0])
  have r : √((4 * dd ν s - 2 * s) / 4 + 3 / 4 * y ^ 2) = √(3 * y ^ 2 + (4 * dd ν s - 2 * s)) / 2 := by
    rw [show (4 * dd ν s - 2 * s) / 4 + 3 / 4 * y ^ 2 = (3 * y ^ 2 + (4 * dd ν s - 2 * s)) / 2 ^ 2 by ring, sqrt_div' _ (by norm_num), sqrt_sq (by norm_num)]
  have i : (s + y ^ 2) ^ 2 - 3 / 4 * ν ^ 2 = y ^ 4 + 2 * s * y ^ 2 + dd ν s ^ 2 := by rw [d2]; ring
  have t0 : 0 < √(3 * y ^ 2 + (4 * dd ν s - 2 * s)) := sqrt_pos.mpr (by positivity)
  have g : 2 * near s (dd ν s) (4 * dd ν s - 2 * s) y =
      2 * (4 * (dd ν s * (1 / 4) + 1 / 2 * y ^ 2) / ((s + y ^ 2) ^ 2 - 3 / 4 * ν ^ 2)) / √((4 * dd ν s - 2 * s) / 4 + 3 / 4 * y ^ 2) := by
    rw [r, i]
    unfold near
    field_simp
    ring
  rw [g]
  exact h.mono (by norm_num) le_rfl

/-- How far outside of the edge of the dark light passes. -/
theorem Here.beside_close : Close 24 q (side ν s - edge ν) ((2 * s - dd ν s - √3 * kk ν) / 4) := by
  have q0 := H.q0.le
  have n0 := H.n0
  have sn := H.s0
  have sq := H.sq
  have q1 := H.q1
  have s2 := H.s2
  have b := H.begin_close.add_mul (H.edge_close.mono (by norm_num : (4 : ℝ) ≤ 10) le_rfl) (by linarith : 0 ≤ s - 3 / 4 * ν)
  have z : Close 0 q ((s - ν) ^ 2) ((s - ν) ^ 2) := ⟨le_rfl, q0, by
    rw [zero_mul, exp_zero]
    exact ⟨pow_pos (sub_pos.mpr H.s0) 2, by linarith, by linarith⟩⟩
  have three : Close 2 q ((2 - s) + (2 - ν) / 2) 3 := by
    refine (Close.of_near (c := 1) (by norm_num) q0 (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl
    rw [abs_le]
    constructor <;> linarith
  have t : Close 14 q (edge ν * edge ν * ((2 - s) + (2 - ν) / 2) / ((2 - s) * (2 - s))) (1 / 2 * (1 / 2) * 3 / (2 * 2)) :=
    (((H.edge_close.mul H.edge_close).mul three).div (H.turn_close.mul H.turn_close)).mono (by norm_num) le_rfl
  have all := ((z.mul t).div b).mono (by norm_num : (0 : ℝ) + 14 + 10 ≤ 24) le_rfl
  have m : 0 < 2 - s := by linarith
  have f : side ν s - edge ν = (s - ν) ^ 2 * (edge ν * edge ν * ((2 - s) + (2 - ν) / 2) / ((2 - s) * (2 - s))) /
      (root ν s * (1 / (2 * (2 - s))) + edge ν * (s - 3 / 4 * ν)) := by
    have n : (2 - s) * (2 - s) ≠ 0 := by positivity
    have e := div_mul_cancel₀ (edge ν * edge ν * ((2 - s) + (2 - ν) / 2)) n
    rw [eq_div_iff b.fpos.ne']
    refine mul_right_cancel₀ n ?_
    linear_combination beside_is H.n0 H.n1 H.s0 H.s1 - (s - ν) ^ 2 * e
  have P := small_is H.n0 H.s0
  have d0 := P.d_pos
  have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith)
  have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have g : (2 * s - dd ν s - √3 * kk ν) / 4 = (s - ν) ^ 2 * (1 / 2 * (1 / 2) * 3 / (2 * 2)) / (dd ν s * (1 / 4) + 1 / 2 * (s - 3 / 4 * ν)) := by
    have k : √3 * kk ν = 3 / 2 * ν := by unfold kk; linear_combination ν / 2 * r3
    rw [k, eq_div_iff b.gpos.ne']
    linear_combination (-1 / 16 : ℝ) * d2
  rw [f, g]
  exact all

theorem Here.lack_close : Close 2 q (lack ν) (kk ν / 2) := by
  have n0 := H.n0
  have sn := H.s0
  have sq := H.sq
  have q1 := H.q1
  have c : 0 < 2 - ν := by linarith
  have h : Close 2 q (ν ^ 2 * ((3 - 2 * ν) / (2 * (2 - ν) ^ 3))) (ν ^ 2 * (3 / 16)) := by
    refine Close.scale (by positivity) ((Close.of_near (c := 1) (by norm_num) H.q0.le (by linarith) (by norm_num) ?_).mono (by norm_num) le_rfl)
    have p3 : ν ^ 3 ≤ ν ^ 2 := pow_le_pow_of_le_one n0.le (by linarith) (by norm_num)
    have p2 : ν ^ 2 ≤ ν * (1 / 50) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith) n0.le
    have p1 : 0 < ν ^ 3 := by positivity
    have p4 : ν ^ 4 ≤ ν ^ 2 := pow_le_pow_of_le_one n0.le (by linarith) (by norm_num)
    have l : 3 / 16 ≤ (3 - 2 * ν) / (2 * (2 - ν) ^ 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 3 * (2 * (2 - ν) ^ 3) = 48 - 72 * ν + 36 * ν ^ 2 - 6 * ν ^ 3 := by ring
      linarith
    have u : (3 - 2 * ν) / (2 * (2 - ν) ^ 3) ≤ 3 / 16 * (1 + ν) := by
      rw [div_le_iff₀ (by positivity)]
      have : 3 / 16 * (1 + ν) * (2 * (2 - ν) ^ 3) = 3 - 3 / 2 * ν - 9 / 4 * ν ^ 2 + 15 / 8 * ν ^ 3 - 3 / 8 * ν ^ 4 := by ring
      linarith
    rw [abs_le]
    constructor <;> linarith
  have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have k : 0 ≤ kk ν / 2 := by unfold kk; positivity
  have e := h.sqrt
  rw [show ν ^ 2 * (3 / 16) = (kk ν / 2) ^ 2 by unfold kk; linear_combination -(ν ^ 2 / 16) * r3, sqrt_sq k, ← lack_sq n0 H.n1] at e
  exact e

/-- What the law says of half of a way, beside what `Between.lean` sums up. -/
theorem Here.law_close : Close 28 q (log (1 + √3 * lack ν / (side ν s - edge ν)) / lack ν) (4 * whole s (kk ν) (dd ν s)) := by
  have r0 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have h := (((H.lack_close.scale r0).div H.beside_close).log.div H.lack_close).mono (by norm_num : (2 : ℝ) + 24 + 2 ≤ 28) le_rfl
  have P := small_is H.n0 H.s0
  have k := P.k_pos
  have o := P.out
  have g : 4 * whole s (kk ν) (dd ν s) = log (1 + √3 * (kk ν / 2) / ((2 * s - dd ν s - √3 * kk ν) / 4)) / (kk ν / 2) := by
    unfold whole
    rw [show √3 * (kk ν / 2) / ((2 * s - dd ν s - √3 * kk ν) / 4) = 2 * √3 * kk ν / (2 * s - dd ν s - √3 * kk ν) by field_simp; ring]
    field_simp
    ring
  rw [g]
  exact h

end

section
variable {m k d e : ℝ} (P : Small m k d e)
include P

/-- Further out light turns so little that `y²` of it adds up to no more than this. -/
theorem Small.near_sq {Y : ℝ} (Y0 : 0 < Y) : ∫ y in (0 : ℝ)..Y, y ^ 2 * near m d e y ≤ 2 * log ((Y ^ 2 + d) / d) := by
  have d0 := P.d_pos
  have e0 := P.e_pos
  have less : ∀ y ∈ Icc 0 Y, y ^ 2 * near m d e y ≤ 4 * y / (y ^ 2 + d) := fun y hy => by
    have y0 := hy.1
    have u := P.under_pos y
    have R0 : 0 < √(3 * y ^ 2 + e) := sqrt_pos.mpr (by positivity)
    have R1 : y ≤ √(3 * y ^ 2 + e) := le_sqrt_of_sq_le (by nlinarith)
    have a : y ^ 2 ≤ y * √(3 * y ^ 2 + e) := (pow_two y).le.trans (mul_le_mul_of_nonneg_left R1 y0)
    have b : 2 * (2 * y ^ 2 + d) ≤ 4 * (y ^ 2 + d) := by linarith
    have c : (y ^ 2 + d) ^ 2 ≤ y ^ 4 + 2 * m * y ^ 2 + d ^ 2 := by
      have := mul_le_mul_of_nonneg_right P.d_le (sq_nonneg y)
      linarith [show (y ^ 2 + d) ^ 2 = y ^ 4 + 2 * (d * y ^ 2) + d ^ 2 by ring]
    have z : 0 < y ^ 2 + d := by positivity
    unfold near
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos u R0) z]
    calc y ^ 2 * (2 * (2 * y ^ 2 + d)) * (y ^ 2 + d) ≤ y * √(3 * y ^ 2 + e) * (4 * (y ^ 2 + d)) * (y ^ 2 + d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) z.le
      _ = 4 * y * √(3 * y ^ 2 + e) * (y ^ 2 + d) ^ 2 := by ring
      _ ≤ 4 * y * √(3 * y ^ 2 + e) * (y ^ 4 + 2 * m * y ^ 2 + d ^ 2) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by ring
  have con : Continuous fun y : ℝ => 4 * y / (y ^ 2 + d) :=
    (by fun_prop : Continuous fun y : ℝ => 4 * y).div (by fun_prop : Continuous fun y : ℝ => y ^ 2 + d) fun y => by positivity
  have hd : ∀ y ∈ uIcc 0 Y, HasDerivAt (fun y => 2 * log (y ^ 2 + d)) (4 * y / (y ^ 2 + d)) y := fun y _ => by
    have z : 0 < y ^ 2 + d := by positivity
    have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine (((sq.add_const d).log z.ne').const_mul 2).congr_deriv ?_
    ring
  have nc := P.near_continuous
  refine (integral_mono_on Y0.le (((continuous_pow 2).mul nc).intervalIntegrable _ _) (con.intervalIntegrable _ _) less).trans ?_
  rw [integral_eq_sub_of_hasDerivAt hd (con.intervalIntegrable _ _), log_div (by positivity) d0.ne']
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith

theorem Small.near_mix (A B Y : ℝ) : ∫ y in (0 : ℝ)..Y, (A * near m d e y + B * (y ^ 2 * near m d e y)) =
    A * summed m k d e Y + B * ∫ y in (0 : ℝ)..Y, y ^ 2 * near m d e y := by
  have nc := P.near_continuous
  have i1 : IntervalIntegrable (fun y => A * near m d e y) volume 0 Y := (nc.const_mul A).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => B * (y ^ 2 * near m d e y)) volume 0 Y := (((continuous_pow 2).mul nc).const_mul B).intervalIntegrable _ _
  rw [integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, P.near_sum]

end

section
variable {ν s : ℝ} (H : Here ν s (3 / 200)) (sh : s ≤ 1 / 200)
include H sh

/-- Away from the horizon light turns by no more than this. -/
theorem Here.way_out {y : ℝ} (hY : 1 / 10 ≤ y) (hy : y ^ 2 ≤ 2 - s) : 0 ≤ way ν s y ∧ way ν s y ≤ 15 / y ^ 3 := by
  have s2 := H.s2
  have y0 : 0 < y := by linarith
  have w1 : 2 * s ≤ y ^ 2 := by nlinarith
  obtain ⟨_, l2⟩ := lack_small H.n0 H.n1
  have l3 := H.hole_near.2.2
  obtain ⟨r0, r1⟩ := H.root_near
  obtain ⟨S1, S2⟩ := H.side_near
  have m : 19 / 10 < 2 - s := by linarith
  have w0 : 0 < y ^ 2 := by positivity
  have low : (y ^ 2) ^ 2 ≤ (s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2 := by
    have a : (2 - (s + y ^ 2)) ^ 2 ≤ 4 := by nlinarith
    have b : (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2 ≤ 9 / 40 * ν ^ 2 * 4 := mul_le_mul l3 a (sq_nonneg _) (by positivity)
    have v : ν ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ H.n0.le H.s0.le 2
    nlinarith [mul_pos s2 w0]
  have n0 : 0 ≤ root ν s / (2 * (2 - s)) + side ν s * y ^ 2 := by positivity
  have n1 : root ν s / (2 * (2 - s)) + side ν s * y ^ 2 ≤ 3 / 4 * y ^ 2 := by
    have a : root ν s / (2 * (2 - s)) ≤ s / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have b : side ν s * y ^ 2 ≤ 51 / 100 * y ^ 2 := by gcongr; linarith
    linarith
  have o : over_turning √(4 - 2 * ν) (s - ν) (y ^ 2) ≤ 3 / y ^ 2 := by
    rw [over_is H.n0 H.n1 H.s0 H.s1]
    calc _ ≤ 4 * (3 / 4 * y ^ 2) / (y ^ 2) ^ 2 := by gcongr
      _ = _ := by field_simp
  have o' : 0 ≤ over_turning √(4 - 2 * ν) (s - ν) (y ^ 2) := by
    rw [over_is H.n0 H.n1 H.s0 H.s1]
    exact div_nonneg (by positivity) ((by positivity : 0 ≤ (y ^ 2) ^ 2).trans low)
  have u : 2 / 5 * y ≤ √(under_turning √(4 - 2 * ν) (s - ν) (y ^ 2)) := by
    refine le_sqrt_of_sq_le (le_trans ?_ (under_pos H.n0 H.n1 H.s0 H.s1 (sq_nonneg y) hy).2)
    linarith [show (2 / 5 * y) ^ 2 = 4 / 25 * y ^ 2 by ring]
  unfold way
  refine ⟨by positivity, ?_⟩
  calc _ ≤ 2 * (3 / y ^ 2) / (2 / 5 * y) := by gcongr
    _ = _ := by field_simp; norm_num

/-- One half of a way, beside what `Between.lean` sums up. -/
theorem Here.leg_near {us : ℝ} (hs : 0 ≤ us) (hs2 : us ≤ 99 / 50) :
    |round_leg (hole ν) us (2 - s) - 2 * whole s (kk ν) (dd ν s)| ≤ 324 * (s * whole s (kk ν) (dd ν s)) + 648 * log (2 / s) + 750 := by
  have n0 := H.n0
  have s2 := H.s2
  have P := small_is H.n0 H.s0
  have d0 := P.d_pos
  have R2 : 0 ≤ 2 - s - us := by linarith
  have Rs : √(2 - s - us) ^ 2 = 2 - s - us := sq_sqrt R2
  have YR : 1 / 10 ≤ √(2 - s - us) := le_sqrt_of_sq_le (by norm_num; linarith)
  have con := way_continuous H.n0 H.n1 H.s0 H.s1 (R := √(2 - s - us)) (by rw [Rs]; linarith)
  have i1 : IntervalIntegrable (way ν s) volume 0 (1 / 10) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact con.mono (Icc_subset_Icc_right YR)
  have i2 : IntervalIntegrable (way ν s) volume (1 / 10) √(2 - s - us) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le YR]
    exact con.mono (Icc_subset_Icc_left (by norm_num))
  have nc := P.near_continuous
  have mc : ∀ A B : ℝ, IntervalIntegrable (fun y => A * near s (dd ν s) (4 * dd ν s - 2 * s) y + B * (y ^ 2 * near s (dd ν s) (4 * dd ν s - 2 * s) y))
      volume 0 (1 / 10) := fun A B => ((nc.const_mul A).add (((continuous_pow 2).mul nc).const_mul B)).intervalIntegrable _ _
  have pt : ∀ y ∈ Icc (0 : ℝ) (1 / 10), |way ν s y - 2 * near s (dd ν s) (4 * dd ν s - 2 * s) y| ≤
      3 * (54 * (s + y ^ 2)) * (2 * near s (dd ν s) (4 * dd ν s - 2 * s) y) := fun y hy => by
    have y2 : y ^ 2 ≤ 1 / 100 := (pow_le_pow_left₀ hy.1 hy.2 2).trans (by norm_num)
    have G : Here ν s (s + y ^ 2) := ⟨H.n0, H.s0, by linarith [sq_nonneg y], by linarith⟩
    exact (G.way_close le_rfl).apart (by linarith)
  have up1 : ∫ y in (0 : ℝ)..(1 / 10), way ν s y ≤ ∫ y in (0 : ℝ)..(1 / 10),
      ((2 + 324 * s) * near s (dd ν s) (4 * dd ν s - 2 * s) y + 324 * (y ^ 2 * near s (dd ν s) (4 * dd ν s - 2 * s) y)) :=
    integral_mono_on (by norm_num) i1 (mc _ _) fun y hy => by linarith [(abs_le.mp (pt y hy)).2]
  have lo1 : ∫ y in (0 : ℝ)..(1 / 10), ((2 - 324 * s) * near s (dd ν s) (4 * dd ν s - 2 * s) y +
      -324 * (y ^ 2 * near s (dd ν s) (4 * dd ν s - 2 * s) y)) ≤ ∫ y in (0 : ℝ)..(1 / 10), way ν s y :=
    integral_mono_on (by norm_num) (mc _ _) i1 fun y hy => by linarith [(abs_le.mp (pt y hy)).1]
  rw [P.near_mix] at up1 lo1
  have N := P.near_sq (Y := 1 / 10) (by norm_num)
  have N2 : log (((1 / 10) ^ 2 + dd ν s) / dd ν s) ≤ log (2 / s) := by
    have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith [H.s0])
    have a : s / 2 ≤ dd ν s := (sq_le_sq₀ (by linarith) d0.le).mp (by rw [d2]; nlinarith [H.s0])
    have b := P.d_le
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ d0 s2]
    nlinarith
  have bound : ∀ y ∈ Icc (1 / 10) √(2 - s - us), 0 ≤ way ν s y ∧ way ν s y ≤ 15 / y ^ 3 := fun y hy =>
    H.way_out sh hy.1 ((pow_le_pow_left₀ (by linarith [hy.1]) hy.2 2).trans (by rw [Rs]; linarith))
  have lo2 : 0 ≤ ∫ y in (1 / 10)..√(2 - s - us), way ν s y := integral_nonneg YR fun y hy => (bound y hy).1
  have up2 : ∫ y in (1 / 10)..√(2 - s - us), way ν s y ≤ 750 := by
    have pos : ∀ y ∈ uIcc (1 / 10) √(2 - s - us), 0 < y := fun y hy => by
      rw [uIcc_of_le YR] at hy
      linarith [hy.1]
    have i3 : IntervalIntegrable (fun y : ℝ => 15 / y ^ 3) volume (1 / 10) √(2 - s - us) :=
      ContinuousOn.intervalIntegrable (continuousOn_const.div (continuous_pow 3).continuousOn fun y hy => (pow_pos (pos y hy) 3).ne')
    refine (integral_mono_on YR i2 i3 fun y hy => (bound y hy).2).trans ?_
    have hd : ∀ y ∈ uIcc (1 / 10) √(2 - s - us), HasDerivAt (fun y : ℝ => -(15 / 2) / y ^ 2) (15 / y ^ 3) y := fun y hy => by
      have y0 := pos y hy
      have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      refine ((hasDerivAt_const y (-(15 / 2) : ℝ)).div sq (by positivity)).congr_deriv ?_
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hd i3]
    have : 0 ≤ 15 / 2 / √(2 - s - us) ^ 2 := by positivity
    rw [neg_div]
    norm_num at this ⊢
    linarith
  have W1 := P.summed_le (1 / 10)
  have W2 := P.whole_le (Y := 1 / 10) (by norm_num)
  have Z0 : 0 ≤ summed s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) (1 / 10) := by
    rw [← P.near_sum]; exact integral_nonneg (by norm_num) fun y _ => P.near_nonneg y
  rw [leg_way H.n0 H.n1 H.s0 H.s1 us, ← integral_add_adjacent_intervals i1 i2]
  have N3 := N.trans (mul_le_mul_of_nonneg_left N2 two_pos.le)
  have sZ := mul_le_mul_of_nonneg_left W1 s2.le
  norm_num at W2
  rw [abs_le]
  constructor <;> linarith

omit sh in
/-- `b` is for how far outside of the edge of the dark light passes, but for a factor near 1. -/
theorem Here.whole_small {b : ℝ} (hb : b = (2 * s - dd ν s - √3 * kk ν) / 4) :
    0 < b ∧ b ≤ 3 / 8 * s ∧ s * whole s (kk ν) (dd ν s) ≤ 7 + 6 / 5 * log (1 / b) := by
  have n0 := H.n0
  have sn := H.s0
  have s2 := H.s2
  have sq := H.sq
  have P := small_is H.n0 H.s0
  have k0 := P.k_pos
  have o := P.out
  have d1 := P.d_le
  have r0 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith)
  have d3 : s / 2 ≤ dd ν s := (sq_le_sq₀ (by linarith) P.d_pos.le).mp (by rw [d2]; nlinarith)
  have k : √3 * kk ν = 3 / 2 * ν := by unfold kk; linear_combination ν / 2 * r3
  have b0 : 0 < b := by rw [hb]; linarith
  have bs : b ≤ 3 / 8 * s := by rw [hb]; linarith
  have W : whole s (kk ν) (dd ν s) = log (1 + 3 * ν / (4 * b)) / (2 * kk ν) := by
    unfold whole
    rw [show 2 * √3 * kk ν = 3 * ν by linear_combination 2 * k, hb, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have lb : 0 ≤ log (1 / b) := log_nonneg (by rw [le_div_iff₀ b0]; linarith)
  have lk : 0 < 2 * kk ν := by positivity
  refine ⟨b0, bs, ?_⟩
  rw [W, ← mul_div_assoc, div_le_iff₀ lk]
  have r17 : 17 / 10 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have r18 : √3 ≤ 7 / 4 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have kv : 2 * kk ν = √3 * ν := by unfold kk; ring
  rw [kv]
  have x0 : 0 < 3 * ν / (4 * b) := by positivity
  rcases le_total ν (s / 2) with c | c
  · have l := log_le_sub_one_of_pos (by linarith : 0 < 1 + 3 * ν / (4 * b))
    have b2 : s / 16 ≤ b := by rw [hb, k]; linarith
    have x1 : 3 * ν / (4 * b) ≤ 3 * ν / (4 * (s / 16)) := by gcongr
    have x2 : s * (3 * ν / (4 * (s / 16))) = 12 * ν := by field_simp; ring
    have h1 : s * log (1 + 3 * ν / (4 * b)) ≤ s * (3 * ν / (4 * (s / 16))) := mul_le_mul_of_nonneg_left (by linarith) s2.le
    have r : 12 * ν ≤ 7 * (√3 * ν) + 7 / 10 * ν := by nlinarith
    have t : 119 / 10 * ν ≤ 7 * (√3 * ν) := by nlinarith
    have r' : 3 = √3 * √3 := by nlinarith
    have r'' : 12 * ν ≤ 7 * (√3 * ν) := by nlinarith
    have : 0 ≤ 6 / 5 * log (1 / b) * (√3 * ν) := by positivity
    linarith
  · have h1 : log (1 + 3 * ν / (4 * b)) ≤ log (1 / b) := by
      refine log_le_log (by positivity) ?_
      rw [show 1 + 3 * ν / (4 * b) = (4 * b + 3 * ν) / 4 / b by field_simp]
      gcongr
      linarith
    have h2 : s * log (1 + 3 * ν / (4 * b)) ≤ 2 * ν * log (1 / b) := mul_le_mul (by linarith) h1 (log_nonneg (by linarith)) (by positivity)
    have h3 : 2 * ν * log (1 / b) ≤ 6 / 5 * √3 * (ν * log (1 / b)) := by
      have : 2 ≤ 6 / 5 * √3 := by linarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg n0.le lb)
      linarith
    have : 0 ≤ 7 * (√3 * ν) := by positivity
    linarith

end

/-- Light and hole as `rate` asks for them. -/
theorem rate_here {ν s : ℝ} (n0 : 0 < ν) (s0 : ν < s) (sh : s < 1 / 200) : Here ν s (3 / 200) ∧ Here ν s s :=
  ⟨⟨n0, s0, by linarith, by norm_num⟩, ⟨n0, s0, le_rfl, by linarith⟩⟩

theorem outside_by {ν s : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10) : passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) = side ν s - edge ν := by
  rw [edge_is n0 n1]; unfold side; ring

/-- Twice one half of a way. -/
theorem half_rate {us ν s : ℝ} (hs : 0 ≤ us) (hs2 : us ≤ 99 / 50) (n0 : 0 < ν) (s0 : ν < s) (sh : s < 1 / 200) :
    0 < side ν s - edge ν ∧ side ν s - edge ν < 1 / 200 ∧
    |2 * round_leg (hole ν) us (2 - s) - log (1 + √3 * lack ν / (side ν s - edge ν)) / lack ν| ≤ 5000 * log (1 / (side ν s - edge ν)) := by
  obtain ⟨H, G⟩ := rate_here n0 s0 sh
  have s2 := H.s2
  have A := H.leg_near sh.le hs hs2
  have B := G.law_close.apart (by linarith)
  have D := G.beside_close.apart (by linarith)
  have p := G.beside_close.fpos
  obtain ⟨b, hb⟩ : ∃ b, b = (2 * s - dd ν s - √3 * kk ν) / 4 := ⟨_, rfl⟩
  obtain ⟨b0, b1, S⟩ := H.whole_small hb
  rw [← hb] at D
  generalize side ν s - edge ν = β at *
  have β2 : β ≤ 2 * b := by
    have := (abs_le.mp D).2
    have : s * b ≤ 1 / 200 * b := by gcongr
    linarith
  have β3 : β < 1 / 200 := by linarith
  refine ⟨p, β3, ?_⟩
  have l1 : log (1 / b) ≤ 1 + log (1 / β) := by
    have h : log (1 / b) ≤ log (2 * (1 / β)) := by
      refine log_le_log (by positivity) ?_
      rw [mul_one_div, div_le_div_iff₀ b0 p]
      linarith
    rw [log_mul two_ne_zero (by positivity)] at h
    linarith [log_two_lt_d9]
  have l2 : log (2 / s) ≤ log (1 / b) := by
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ s2 b0]
    linarith
  have l3 : 5 ≤ log (1 / β) := by
    rw [le_log_iff_exp_le (by positivity)]
    have e : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
    have f : exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5
    have g : (200 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ p]; linarith
    rw [e]
    refine f.trans (le_trans ?_ g)
    norm_num
  generalize log (1 + √3 * lack ν / β) / lack ν = L at *
  generalize round_leg (hole ν) us (2 - s) = T at *
  generalize whole s (kk ν) (dd ν s) = W at *
  obtain ⟨A1, A2⟩ := abs_le.mp A
  obtain ⟨B1, B2⟩ := abs_le.mp B
  rw [abs_le]
  constructor <;> linarith

/-- How far what light turns by is from what the law says. `us` and `ue` stand for where light sets out and where it is seen, `2 - s` for where it turns back. -/
theorem rate {us ue ν s : ℝ} (hs : 0 ≤ us) (hs2 : us ≤ 99 / 50) (he : 0 ≤ ue) (he2 : ue ≤ 99 / 50) (n0 : 0 < ν) (s0 : ν < s) (sh : s < 1 / 200) :
    |round_leg (hole ν) us (2 - s) + round_leg (hole ν) ue (2 - s) -
        log (1 + √3 * lack ν / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))) / lack ν| ≤
      5000 * log (1 / (passing (hole ν) (2 - s) - passing (hole ν) (2 - ν))) := by
  rw [outside_by n0 (by linarith)]
  obtain ⟨a1, a2⟩ := abs_le.mp (half_rate hs hs2 n0 s0 sh).2.2
  obtain ⟨b1, b2⟩ := abs_le.mp (half_rate he he2 n0 s0 sh).2.2
  rw [abs_le]
  constructor <;> linarith

/-- Light does turn. -/
theorem leg_pos {us ν s : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10) (s0 : ν < s) (s1 : s < 1 / 10) (hs : 0 ≤ us) (hs2 : us < 2 - s) :
    0 < round_leg (hole ν) us (2 - s) := by
  have R2 : 0 < 2 - s - us := by linarith
  have Rs : √(2 - s - us) ^ 2 = 2 - s - us := sq_sqrt R2.le
  have con := way_continuous n0 n1 s0 s1 (R := √(2 - s - us)) (by rw [Rs]; linarith)
  rw [leg_way n0 n1 s0 s1 us]
  refine intervalIntegral_pos_of_pos_on (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (sqrt_nonneg _)])) (fun y hy => ?_) (sqrt_pos.mpr R2)
  have y2 : y ^ 2 ≤ 2 - s := (pow_le_pow_left₀ hy.1.le hy.2.le 2).trans (by rw [Rs]; linarith)
  have u := (under_pos n0 n1 s0 s1 (sq_nonneg y) y2).1
  have r := (root_sq n0 n1 s0 s1).2
  have S := (side_eq n0 n1 s0 s1).2
  have m : 0 < 2 - s := by linarith
  have s2 : 0 < s := n0.trans s0
  have d := outside n0 n1 s0 s1 (q := s + y ^ 2) (by linarith [sq_nonneg y]) (by linarith)
  have d' : 0 < (s + y ^ 2) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + y ^ 2)) ^ 2 := lt_of_lt_of_le (by positivity) d
  unfold way
  rw [over_is n0 n1 s0 s1]
  have := sqrt_pos.mpr u
  positivity

/-- From how far apart the angles are to how far apart the rings are. -/
theorem ring_from {κ β T E : ℝ} (k0 : 0 < κ) (b0 : 0 < β) (T0 : 0 < T) (h : |T - log (1 + √3 * κ / β) / κ| ≤ E) (small : κ * E ≤ 1) :
    |β / (√3 * κ / (exp (κ * T) - 1)) - 1| ≤ 2 * (κ + β) * E := by
  have r1 : 1 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have E0 : 0 ≤ E := (abs_nonneg _).trans h
  have u0 : 0 < √3 * κ / β := by positivity
  have x0 : 0 < exp (κ * T) - 1 := by linarith [add_one_le_exp (κ * T), mul_pos k0 T0]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = κ * T - log (1 + √3 * κ / β) := ⟨_, rfl⟩
  have d1 : |δ| ≤ κ * E := by
    have : δ = κ * (T - log (1 + √3 * κ / β) / κ) := by rw [hδ]; field_simp
    rw [this, abs_mul, abs_of_pos k0]
    gcongr
  have e : exp (κ * T) = (1 + √3 * κ / β) * exp δ := by
    rw [show κ * T = log (1 + √3 * κ / β) + δ by rw [hδ]; ring, exp_add, exp_log (by linarith)]
  have d2 := abs_exp_sub_one_le (d1.trans small)
  have f : β / (√3 * κ / (exp (κ * T) - 1)) - 1 = (1 + β / (√3 * κ)) * (exp δ - 1) := by
    rw [e]; field_simp; ring
  have g : β / (√3 * κ) ≤ β / κ := by
    refine div_le_div_of_nonneg_left b0.le k0 ?_
    nlinarith
  rw [f, abs_mul, abs_of_pos (by positivity)]
  calc (1 + β / (√3 * κ)) * |exp δ - 1| ≤ (1 + β / κ) * (2 * (κ * E)) := by
        refine mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The light-ring law with bounds in numbers, in the units of the papers: the weight of the hole is 1, it turns with `a = √(1 - κ²)`, and light sets out from
`rs` and is seen at `ro`. It passes at `b`, turns back at `r₀` and turns by `T` in all; `bc` is the edge of the dark, for the light that can only just go
round, at `rc`. -/
theorem how_fast {rs ro κ : ℝ} (hs : 51 / 50 ≤ rs) (ho : 51 / 50 ≤ ro) (k0 : 0 < κ) (k1 : κ ≤ 1 / 1000) : ∃ rc bc, 1 < rc ∧ rc < 1 + 1 / 400 ∧
    (∀ r, 0 < r → depth (√(1 - κ ^ 2) / 2) (bc / 2) (2 / r) = (1 - rc / r) ^ 2 * (1 + 2 * (rc / r))) ∧
    ∀ r₀, rc < r₀ → r₀ < 1 + 1 / 400 → ∃ b, bc < b ∧ b = 2 * passing (√(1 - κ ^ 2) / 2) (2 / r₀) ∧ depth (√(1 - κ ^ 2) / 2) (b / 2) (2 / r₀) = 0 ∧
      ∀ T, T = round_leg (√(1 - κ ^ 2) / 2) (2 / rs) (2 / r₀) + round_leg (√(1 - κ ^ 2) / 2) (2 / ro) (2 / r₀) →
        |T - log (1 + 2 * √3 * κ / (b - bc)) / κ| ≤ 5000 * log (2 / (b - bc)) ∧
        (5000 * κ * log (2 / (b - bc)) ≤ 1 →
          |(b - bc) / (2 * √3 * κ / (exp (κ * T) - 1)) - 1| ≤ 5000 * (2 * κ + (b - bc)) * log (2 / (b - bc))) := by
  have us : ∀ r : ℝ, 51 / 50 ≤ r → 0 ≤ 2 / r ∧ 2 / r ≤ 99 / 50 := fun r hr => ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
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
    obtain ⟨s, hs'⟩ : ∃ s, s = 2 - 2 / r₀ := ⟨_, rfl⟩
    have e : 2 / r₀ = 2 - s := by rw [hs']; ring
    have s0 : ν < s := by
      rw [div_lt_iff₀ c] at g1
      have : 2 / r₀ < 2 - ν := by rw [div_lt_iff₀ r1]; linarith
      linarith
    have sh : s < 1 / 200 := by
      have : 2 - 1 / 200 < 2 / r₀ := by rw [lt_div_iff₀ r1]; linarith
      linarith
    obtain ⟨p, p1, _⟩ := half_rate le_rfl (by norm_num) n0 s0 sh
    have R := rate (us rs hs).1 (us rs hs).2 (us ro ho).1 (us ro ho).2 n0 s0 sh
    rw [← outside_by n0 n1] at p p1
    have turned : ∀ u, 0 ≤ u → u ≤ 99 / 50 → 0 < round_leg (hole ν) u (2 - s) := fun u u0 u1 => leg_pos n0 n1 s0 (by linarith) u0 (by linarith)
    have T0 := add_pos (turned _ (us rs hs).1 (us rs hs).2) (turned _ (us ro ho).1 (us ro ho).2)
    refine ⟨2 * passing (hole ν) (2 - s), by linarith, by rw [← hk, e], ?_, fun T hT => ?_⟩
    · rw [← hk, e, mul_div_cancel_left₀ _ two_ne_zero]
      exact turns_back n0 n1 s0 (by linarith)
    · rw [← hk, e] at hT
      rw [← hT] at R T0
      rw [← mul_sub]
      generalize passing (hole ν) (2 - s) - passing (hole ν) (2 - ν) = β at *
      rw [lk] at R
      have q1 : 2 * √3 * κ / (2 * β) = √3 * κ / β := by rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
      have q2 : 2 / (2 * β) = 1 / β := by field_simp
      rw [q1, q2]
      refine ⟨R, fun small => ?_⟩
      have := ring_from k0 p T0 R (by linarith)
      rw [show 2 * √3 * κ / (exp (κ * T) - 1) = 2 * (√3 * κ / (exp (κ * T) - 1)) by ring, mul_div_mul_left _ _ two_ne_zero]
      linarith

end BlackHole.Between
