import BlackHole.Between
import BlackHole.EveryTurning

/-!
Light in the plane of the gas of a nearly fastest hole, close to the horizon, is what `Between.lean` sums up, to within a factor that goes to 1 as the hole
nears the fastest and light the place where it goes round, and does so in whatever order these two come (`way_alike`). With `ν` for how little the hole lacks,
light goes round it at `2 - ν` (1 over radii), and turns back at `2 - s`, with `s` greater than `ν`.
-/

namespace BlackHole.Between

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- Two numbers that change together, and whose ratio goes to 1. -/
structure Alike {α : Type*} (l : Filter α) (f g : α → ℝ) : Prop where
  pos : ∀ᶠ x in l, 0 < g x
  small : ∀ ε, 0 < ε → ∀ᶠ x in l, |f x - g x| ≤ ε * g x

namespace Alike

variable {α : Type*} {l : Filter α} {f g f' g' h c r : α → ℝ} {c₀ : ℝ}

theorem tends (H : Alike l f g) : Tendsto (fun x => f x / g x) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [H.pos, H.small (ε / 2) (by positivity)] with x p s
  rw [Real.dist_eq, show f x / g x - 1 = (f x - g x) / g x by field_simp, abs_div, abs_of_pos p, div_lt_iff₀ p]
  nlinarith

theorem of_tends (p : ∀ᶠ x in l, 0 < g x) (t : Tendsto (fun x => f x / g x) l (𝓝 1)) : Alike l f g := by
  refine ⟨p, fun ε hε => ?_⟩
  filter_upwards [p, Metric.tendsto_nhds.mp t ε hε] with x p s
  rw [Real.dist_eq, show f x / g x - 1 = (f x - g x) / g x by field_simp, abs_div, abs_of_pos p, div_lt_iff₀ p] at s
  exact s.le

theorem of_rel (p : ∀ᶠ x in l, 0 < g x) (hr : Tendsto r l (𝓝 0)) (H : ∀ᶠ x in l, |f x - g x| ≤ r x * g x) : Alike l f g := by
  refine ⟨p, fun ε hε => ?_⟩
  filter_upwards [p, H, hr.eventually (gt_mem_nhds hε)] with x p s t
  exact s.trans (mul_le_mul_of_nonneg_right t.le p.le)

theorem const (hc : 0 < c₀) (t : Tendsto f l (𝓝 c₀)) : Alike l f fun _ => c₀ :=
  of_tends (Eventually.of_forall fun _ => hc) (by simpa [div_self hc.ne'] using t.div_const c₀)

theorem refl (p : ∀ᶠ x in l, 0 < g x) : Alike l g g :=
  ⟨p, fun ε hε => by filter_upwards [p] with x p; simp only [sub_self, abs_zero]; positivity⟩

theorem congr (H : Alike l f g) (hf : ∀ᶠ x in l, f' x = f x) (hg : ∀ᶠ x in l, g' x = g x) : Alike l f' g' := by
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [H.pos, hg] with x p e; rwa [e]
  · filter_upwards [H.small ε hε, hf, hg] with x p e e'; rwa [e, e']

theorem fpos (H : Alike l f g) : ∀ᶠ x in l, 0 < f x := by
  filter_upwards [H.pos, H.small (1 / 2) (by norm_num)] with x p s
  linarith [(abs_le.mp s).1]

theorem mul (H : Alike l f g) (H' : Alike l f' g') : Alike l (fun x => f x * f' x) fun x => g x * g' x := by
  refine of_tends ?_ ?_
  · filter_upwards [H.pos, H'.pos] with x p p'; positivity
  · have t := H.tends.mul H'.tends
    rw [mul_one] at t
    exact t.congr fun x => (mul_div_mul_comm _ _ _ _).symm

theorem div (H : Alike l f g) (H' : Alike l f' g') : Alike l (fun x => f x / f' x) fun x => g x / g' x := by
  refine of_tends ?_ ?_
  · filter_upwards [H.pos, H'.pos] with x p p'; positivity
  · have t := H.tends.div H'.tends one_ne_zero
    rw [div_one] at t
    exact t.congr fun x => (div_div_div_comm _ _ _ _).symm

theorem sqrt (H : Alike l f g) : Alike l (fun x => √(f x)) fun x => √(g x) := by
  refine of_tends ?_ ?_
  · filter_upwards [H.pos] with x p; exact sqrt_pos.mpr p
  · have t := (continuous_sqrt.tendsto 1).comp H.tends
    rw [sqrt_one] at t
    refine t.congr' ?_
    filter_upwards [H.pos] with x p
    exact sqrt_div' _ p.le

theorem add (H : Alike l f g) (H' : Alike l f' g') : Alike l (fun x => f x + f' x) fun x => g x + g' x := by
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [H.pos, H'.pos] with x p p'; positivity
  · filter_upwards [H.small ε hε, H'.small ε hε] with x s s'
    calc |f x + f' x - (g x + g' x)| = |(f x - g x) + (f' x - g' x)| := by ring_nf
      _ ≤ |f x - g x| + |f' x - g' x| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- What is added may be nothing at times, as long as it is the same thing times a number that settles. -/
theorem add_mul (H : Alike l f g) (hc : 0 < c₀) (t : Tendsto c l (𝓝 c₀)) (hh : ∀ᶠ x in l, 0 ≤ h x) :
    Alike l (fun x => f x + c x * h x) fun x => g x + c₀ * h x := by
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [H.pos, hh] with x p p'; positivity
  · filter_upwards [H.small ε hε, (const hc t).small ε hε, hh] with x s s' p
    calc |f x + c x * h x - (g x + c₀ * h x)| = |(f x - g x) + (c x - c₀) * h x| := by ring_nf
      _ ≤ |f x - g x| + |c x - c₀| * h x := by rw [← abs_of_nonneg p, ← abs_mul, abs_of_nonneg p]; exact abs_add_le _ _
      _ ≤ ε * g x + ε * c₀ * h x := add_le_add s (mul_le_mul_of_nonneg_right s' p)
      _ = _ := by ring

theorem within (H : Alike l f g) {η : ℝ} (hη : 0 < η) : ∀ᶠ x in l, Within (1 + η) (f x) (g x) := by
  have e0 : 0 < min (η / 2) (1 / 2) := by positivity
  filter_upwards [H.pos, H.small _ e0] with x p s
  exact (Within.of_near p e0.le (min_le_right _ _) s).mono (by linarith) (by linarith [min_le_left (η / 2) (1 / 2 : ℝ)])

theorem of_within (H : ∀ η, 0 < η → ∀ᶠ x in l, Within (1 + η) (f x) (g x)) : Alike l f g := by
  refine ⟨(H 1 one_pos).mono fun x h => h.g_pos, fun ε hε => ?_⟩
  have e0 : 0 < min (ε / 2) 1 := by positivity
  filter_upwards [H _ e0] with x h
  have a := min_le_left (ε / 2) 1
  have b := min_le_right (ε / 2) 1
  generalize min (ε / 2) 1 = η at *
  have g0 := h.g_pos
  have f0 : 0 < f x := h.c_pos_f_pos (by linarith)
  have u := h.up
  have w := h.low
  have : η * g x ≤ ε / 2 * g x := by gcongr
  have : η * f x ≤ η * ((1 + η) * g x) := by gcongr
  have : η * (η * g x) ≤ 1 * (η * g x) := by gcongr
  rw [abs_le]
  constructor <;> nlinarith

theorem log (H : Alike l f g) : Alike l (fun x => Real.log (1 + f x)) fun x => Real.log (1 + g x) :=
  of_within fun η hη => (H.within hη).mono fun _ h => h.log (by linarith)

end Alike

/-- How fast the hole turns. -/
noncomputable def hole (ν : ℝ) : ℝ := turning √(4 - 2 * ν)

/-- How little it lacks of the fastest. -/
noncomputable def lack (ν : ℝ) : ℝ := √(1 - 4 * hole ν ^ 2)

noncomputable def root (ν s : ℝ) : ℝ := 2 * √(1 - (2 - s) + hole ν ^ 2 * (2 - s) ^ 2)

/-- How far aside light passes, counted from the hole's own turning. -/
noncomputable def side (ν s : ℝ) : ℝ := passing (hole ν) (2 - s) - hole ν

/-- The same for the edge of the dark. -/
noncomputable def edge (ν : ℝ) : ℝ := 4 / √(4 - 2 * ν) ^ 3

noncomputable def kk (ν : ℝ) : ℝ := √3 / 2 * ν

noncomputable def dd (ν s : ℝ) : ℝ := √(s ^ 2 - 3 / 4 * ν ^ 2)

/-- By how much light turns, with where it is as `2 - s - y²`. -/
noncomputable def way (ν s y : ℝ) : ℝ := 2 * over_turning √(4 - 2 * ν) (s - ν) (y ^ 2) / √(under_turning √(4 - 2 * ν) (s - ν) (y ^ 2))

theorem side_is (ν s : ℝ) : side ν s = 1 / ((2 - s) * (hole ν * (2 - s) + √(1 - (2 - s) + hole ν ^ 2 * (2 - s) ^ 2))) := by
  unfold side passing
  ring

/-! What holds without any limit. -/

section
variable {ν : ℝ} (n0 : 0 < ν) (n1 : ν < 1 / 10)
include n0 n1

theorem edge_pos : 0 < edge ν := by
  have : 0 < √(4 - 2 * ν) := sqrt_pos.mpr (by linarith)
  unfold edge
  positivity

theorem edge_sq : edge ν ^ 2 * (2 - ν) ^ 3 = 2 := by
  have p : 0 < √(4 - 2 * ν) := sqrt_pos.mpr (by linarith)
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have c : 2 - ν = √(4 - 2 * ν) ^ 2 / 2 := by linarith
  unfold edge
  rw [c]
  field_simp
  norm_num

theorem hole_edge : hole ν = edge ν * (1 - 3 / 4 * ν) := by
  have p : 0 < √(4 - 2 * ν) := sqrt_pos.mpr (by linarith)
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  unfold hole turning edge
  rw [p2]
  field_simp
  ring

theorem hole_pos : 0 < hole ν := by
  rw [hole_edge n0 n1]
  exact mul_pos (edge_pos n0 n1) (by linarith)

theorem lack_sq : 1 - 4 * hole ν ^ 2 = ν ^ 2 * ((3 - 2 * ν) / (2 * (2 - ν) ^ 3)) := by
  have c : 0 < 2 - ν := by linarith
  have e : edge ν ^ 2 = 2 / (2 - ν) ^ 3 := by rw [eq_div_iff (by positivity)]; exact edge_sq n0 n1
  rw [hole_edge n0 n1, mul_pow, e]
  field_simp
  ring

theorem lack_small : 40 * (1 - 4 * hole ν ^ 2) ≤ 9 * ν ^ 2 ∧ 0 < 1 - 4 * hole ν ^ 2 := by
  have c : 0 < 2 - ν := by linarith
  have a : 0 < 3 - 2 * ν := by linarith
  rw [lack_sq n0 n1]
  refine ⟨?_, by positivity⟩
  have : (3 - 2 * ν) / (2 * (2 - ν) ^ 3) ≤ 9 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_pos n0 2, pow_pos n0 3, mul_pos (pow_pos n0 2) (by linarith : 0 < 6 - ν)]
  nlinarith [pow_pos n0 2]

variable {s : ℝ} (s0 : ν < s) (s1 : s < 1 / 10)
include s0 s1

/-- Outside of the horizon all along. -/
theorem outside {q : ℝ} (hq : s ≤ q) (hq2 : q ≤ 2) : q ^ 2 / 10 ≤ q ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - q) ^ 2 := by
  obtain ⟨a, b⟩ := lack_small n0 n1
  have h1 : (2 - q) ^ 2 ≤ 4 := by nlinarith
  have h2 : (1 - 4 * hole ν ^ 2) * (2 - q) ^ 2 ≤ (1 - 4 * hole ν ^ 2) * 4 := by gcongr
  have h3 : ν ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ n0.le (by linarith) 2
  linarith

theorem root_sq : root ν s ^ 2 = s ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 ∧ 0 < root ν s := by
  have h := outside n0 n1 s0 s1 le_rfl (by linarith)
  have i : s ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2 = 4 * (1 - (2 - s) + hole ν ^ 2 * (2 - s) ^ 2) := by ring
  have p : 0 < 1 - (2 - s) + hole ν ^ 2 * (2 - s) ^ 2 := by
    have : 0 < s ^ 2 := pow_pos (n0.trans s0) 2
    linarith
  unfold root
  refine ⟨?_, by positivity⟩
  rw [i, mul_pow, sq_sqrt p.le]
  norm_num

theorem side_eq : side ν s * ((2 - s) * (2 * hole ν * (2 - s) + root ν s)) = 2 ∧ 0 < side ν s := by
  have a := hole_pos n0 n1
  have m : 0 < 2 - s := by linarith
  have r := (root_sq n0 n1 s0 s1).2
  rw [side_is]
  have e : √(1 - (2 - s) + hole ν ^ 2 * (2 - s) ^ 2) = root ν s / 2 := by unfold root; ring
  rw [e]
  exact ⟨by field_simp, by positivity⟩

theorem side_quad : side ν s ^ 2 * (2 - s) ^ 2 * (1 - (2 - s)) + 2 * hole ν * side ν s * (2 - s) ^ 2 = 1 := by
  have h := (side_eq n0 n1 s0 s1).1
  have r := (root_sq n0 n1 s0 s1).1
  linear_combination (side ν s * (2 - s) * root ν s + 2 - 2 * side ν s * (2 - s) ^ 2 * hole ν) / 4 * h - side ν s ^ 2 * (2 - s) ^ 2 / 4 * r

theorem side_turn : hole ν + side ν s - side ν s * (2 - s) = root ν s / (2 * (2 - s)) := by
  have m : 0 < 2 - s := by linarith
  have a := hole_pos n0 n1
  have h := (side_eq n0 n1 s0 s1).1
  have r := root_sq n0 n1 s0 s1
  have r2 := r.2
  have t : 0 < 2 * hole ν * (2 - s) + root ν s := by positivity
  rw [eq_div_iff (by positivity)]
  refine mul_right_cancel₀ t.ne' ?_
  linear_combination 2 * (1 - (2 - s)) * h - r.1

theorem over_is (w : ℝ) : over_turning √(4 - 2 * ν) (s - ν) w =
    4 * (root ν s / (2 * (2 - s)) + side ν s * w) / ((s + w) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + w)) ^ 2) := by
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have pp : √(4 - 2 * ν) ^ 2 / 2 - (s - ν) = 2 - s := by rw [p2]; ring
  have b : passing (hole ν) (2 - s) = hole ν + side ν s := by unfold side; ring
  unfold over_turning
  rw [pp, show turning √(4 - 2 * ν) = hole ν from rfl, b]
  unfold goes_round
  have e : hole ν + side ν s - (hole ν + side ν s - hole ν) * (2 - s - w) = root ν s / (2 * (2 - s)) + side ν s * w := by
    rw [← side_turn n0 n1 s0 s1]; ring
  have f : 1 - (2 - s - w) + hole ν ^ 2 * (2 - s - w) ^ 2 = ((s + w) ^ 2 - (1 - 4 * hole ν ^ 2) * (2 - (s + w)) ^ 2) / 4 := by ring
  rw [e, f, div_div_eq_mul_div, mul_comm]

noncomputable def far (ν s : ℝ) : ℝ := 2 / (2 - s) - side ν s ^ 2 * (2 - s) ^ 2

theorem under_is (w : ℝ) : under_turning √(4 - 2 * ν) (s - ν) w =
    far ν s + (side ν s * (3 * side ν s * (2 - s) - side ν s - 2 * hole ν) - side ν s ^ 2 * w) * w := by
  have m : 0 < 2 - s := by linarith
  have p2 : √(4 - 2 * ν) ^ 2 = 4 - 2 * ν := sq_sqrt (by linarith)
  have pp : √(4 - 2 * ν) ^ 2 / 2 - (s - ν) = 2 - s := by rw [p2]; ring
  have b : passing (hole ν) (2 - s) = hole ν + side ν s := by unfold side; ring
  have q := side_quad n0 n1 s0 s1
  have q' : 2 / (2 - s) = 2 * (side ν s ^ 2 * (2 - s) * (1 - (2 - s)) + 2 * hole ν * side ν s * (2 - s)) := by
    rw [div_eq_iff m.ne']
    linear_combination (-2 : ℝ) * q
  unfold under_turning far
  rw [pp, show turning √(4 - 2 * ν) = hole ν from rfl, b, q']
  ring

noncomputable def gg (ν s : ℝ) : ℝ := 24 * (s + ν) - 16 * (s ^ 2 + s * ν + ν ^ 2) - 36 * ν * s + 24 * ν * s * (s + ν) - 9 * ν ^ 2 * s ^ 2

noncomputable def jj (ν s : ℝ) : ℝ := 2 * s - 2 * s ^ 2 + 2 * (1 - 4 * hole ν ^ 2) * (2 - s) ^ 2

theorem far_is (h : 0 < root ν s * (4 * hole ν * (2 - s)) + jj ν s) : far ν s =
    8 / ((2 - ν) ^ 3 * (2 - s) * (2 * hole ν * (2 - s) + root ν s) ^ 2) * ((s - ν) * gg ν s) / (root ν s * (4 * hole ν * (2 - s)) + jj ν s) := by
  have m : 0 < 2 - s := by linarith
  have c : 0 < 2 - ν := by linarith
  have a := hole_pos n0 n1
  obtain ⟨r1, r2⟩ := root_sq n0 n1 s0 s1
  have t : 0 < 2 * hole ν * (2 - s) + root ν s := by positivity
  have e := (side_eq n0 n1 s0 s1).1
  have hs : side ν s * (2 - s) = 2 / (2 * hole ν * (2 - s) + root ν s) := by rw [eq_div_iff t.ne']; linear_combination e
  have A2 : 4 * hole ν ^ 2 * (2 * (2 - ν) ^ 3) = 2 * (2 - ν) ^ 3 - ν ^ 2 * (3 - 2 * ν) := by
    have l := lack_sq n0 n1
    have : ν ^ 2 * ((3 - 2 * ν) / (2 * (2 - ν) ^ 3)) * (2 * (2 - ν) ^ 3) = ν ^ 2 * (3 - 2 * ν) := by field_simp
    linear_combination -(2 * (2 - ν) ^ 3) * l - this
  have one : (2 * hole ν * (2 - s) + root ν s) ^ 2 - 2 * (2 - s) = root ν s * (4 * hole ν * (2 - s)) - jj ν s := by
    unfold jj
    linear_combination r1
  have two : (root ν s * (4 * hole ν * (2 - s)) - jj ν s) * (root ν s * (4 * hole ν * (2 - s)) + jj ν s) * (2 - ν) ^ 3 = 4 * ((s - ν) * gg ν s) := by
    unfold jj gg
    linear_combination 16 * hole ν ^ 2 * (2 - s) ^ 2 * (2 - ν) ^ 3 * r1 + 4 * (2 - s) ^ 3 * A2
  unfold far
  rw [show side ν s ^ 2 * (2 - s) ^ 2 = (side ν s * (2 - s)) ^ 2 by ring, hs]
  rw [show 2 / (2 - s) - (2 / (2 * hole ν * (2 - s) + root ν s)) ^ 2 =
    2 * ((2 * hole ν * (2 - s) + root ν s) ^ 2 - 2 * (2 - s)) / ((2 - s) * (2 * hole ν * (2 - s) + root ν s) ^ 2) by field_simp, one, eq_div_iff h.ne']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * ((2 - s) * (2 * hole ν * (2 - s) + root ν s) ^ 2) * two

theorem beside_is : (side ν s - edge ν) * ((2 - s) ^ 2 * (root ν s * (1 / (2 * (2 - s))) + edge ν * (s - 3 / 4 * ν))) =
    (s - ν) ^ 2 * (edge ν ^ 2 * ((2 - s) + (2 - ν) / 2)) := by
  have q := side_quad n0 n1 s0 s1
  have t := side_turn n0 n1 s0 s1
  have e := edge_sq n0 n1
  have a := hole_edge n0 n1
  rw [mul_one_div, ← t, a]
  rw [a] at q
  linear_combination q - 1 / 2 * e

omit n1 s1 in
/-- What `Between.lean` asks for. -/
theorem small_is : Small s (kk ν) (dd ν s) (4 * dd ν s - 2 * s) := by
  have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have r0 : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have s2 : ν ^ 2 < s ^ 2 := pow_lt_pow_left₀ s0 n0.le two_ne_zero
  have d2 : dd ν s ^ 2 = s ^ 2 - 3 / 4 * ν ^ 2 := sq_sqrt (by nlinarith)
  have d0 : 0 < dd ν s := sqrt_pos.mpr (by nlinarith)
  have k : √3 * kk ν = 3 / 2 * ν := by unfold kk; linear_combination ν / 2 * r3
  refine ⟨by unfold kk; positivity, d0, ?_, ?_, rfl, ?_⟩
  · have : s / 2 < dd ν s := lt_of_pow_lt_pow_left₀ 2 d0.le (by rw [d2]; linarith)
    linarith
  · rw [d2]; unfold kk; linear_combination ν ^ 2 / 4 * r3
  · rw [k]
    have : dd ν s < 2 * s - 3 / 2 * ν := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [d2]; nlinarith [pow_pos (sub_pos.mpr s0) 2])
    linarith

end

theorem over_at {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : g x ≠ 0) :
    ContinuousAt (fun x => f x / g x) x := hf.div hg h

/-! The limits: `x` is `(ν, s, y)`. -/

/-- Close to the fastest, close to where light goes round, in whatever order. -/
def region : Filter (ℝ × ℝ × ℝ) := 𝓝 0 ⊓ 𝓟 {x | 0 < x.1 ∧ x.1 < x.2.1}

theorem inside : ∀ᶠ x in region, 0 < x.1 ∧ x.1 < x.2.1 := mem_inf_of_right (mem_principal_self _)

theorem at_corner {f : ℝ × ℝ × ℝ → ℝ} {c : ℝ} (h : ContinuousAt f 0) (e : f 0 = c) : Tendsto f region (𝓝 c) :=
  e ▸ h.tendsto.mono_left inf_le_left

noncomputable abbrev all (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (hole x.1, root x.1 x.2.1, side x.1 x.2.1, edge x.1, x.1, x.2.1, x.2.2)

theorem all_tends : Tendsto all region (𝓝 (1 / 2, 0, 1 / 2, 1 / 2, 0, 0, 0)) := by
  have r4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have cp : ContinuousAt (fun x : ℝ × ℝ × ℝ => √(4 - 2 * x.1)) 0 := by fun_prop
  have v : √(4 - 2 * (0 : ℝ × ℝ × ℝ).1) = 2 := by simp [r4]
  have cA : ContinuousAt (fun x : ℝ × ℝ × ℝ => hole x.1) 0 := by
    unfold hole turning
    exact over_at (((cp.pow 2).const_mul 3).sub continuousAt_const) ((cp.pow 3).const_mul 2) (by rw [v]; norm_num)
  have vA : hole (0 : ℝ × ℝ × ℝ).1 = 1 / 2 := by unfold hole turning; rw [v]; norm_num
  have cs : ContinuousAt (fun x : ℝ × ℝ × ℝ => 2 - x.2.1) 0 := by fun_prop
  have cr : ContinuousAt (fun x : ℝ × ℝ × ℝ => √(1 - (2 - x.2.1) + hole x.1 ^ 2 * (2 - x.2.1) ^ 2)) 0 :=
    ((continuousAt_const.sub cs).add ((cA.pow 2).mul (cs.pow 2))).sqrt
  have vr : √(1 - (2 - (0 : ℝ × ℝ × ℝ).2.1) + hole (0 : ℝ × ℝ × ℝ).1 ^ 2 * (2 - (0 : ℝ × ℝ × ℝ).2.1) ^ 2) = 0 := by rw [vA]; norm_num
  refine (at_corner cA vA).prodMk_nhds ((at_corner (cr.const_mul 2) (by rw [vr]; norm_num)).prodMk_nhds (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)))
  · simp only [side_is]
    refine at_corner (over_at continuousAt_const (cs.mul ((cA.mul cs).add cr)) ?_) ?_
    · rw [vr, vA]; norm_num
    · rw [vr, vA]; norm_num
  · unfold edge
    exact at_corner (over_at continuousAt_const (cp.pow 3) (by rw [v]; norm_num)) (by rw [v]; norm_num)
  · exact (at_corner (by fun_prop) rfl).prodMk_nhds ((at_corner (by fun_prop) rfl).prodMk_nhds (at_corner (by fun_prop) rfl))

theorem lim {G : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {c : ℝ} (h : ContinuousAt G (1 / 2, 0, 1 / 2, 1 / 2, 0, 0, 0))
    (e : G (1 / 2, 0, 1 / 2, 1 / 2, 0, 0, 0) = c) :
    Tendsto (fun x => G (all x)) region (𝓝 c) := (e ▸ h.tendsto).comp all_tends

theorem close_by : ∀ᶠ x in region, 0 < x.1 ∧ x.1 < 1 / 10 ∧ x.1 < x.2.1 ∧ x.2.1 < 1 / 10 := by
  have t : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.1) region (𝓝 0) := at_corner (by fun_prop) rfl
  filter_upwards [inside, t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with x h1 h2
  exact ⟨h1.1, h1.2.trans h2, h1.2, h2⟩

/-- How little the hole lacks, squared, over `ν²`. -/
theorem lack_tends : Tendsto (fun x : ℝ × ℝ × ℝ => (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3)) region (𝓝 (3 / 16)) :=
  at_corner (over_at (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)

/-- What is under it all: how far outside of the horizon light is. -/
theorem height_alike {q : ℝ × ℝ × ℝ → ℝ} (hq : Tendsto q region (𝓝 0)) (h : ∀ᶠ x in region, x.2.1 ≤ q x) :
    Alike region (fun x => q x ^ 2 - (1 - 4 * hole x.1 ^ 2) * (2 - q x) ^ 2) fun x => q x ^ 2 - 3 / 4 * x.1 ^ 2 := by
  have t : Tendsto (fun x : ℝ × ℝ × ℝ => 4 * |3 / 4 - (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) * (2 - q x) ^ 2|) region (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (3 / 4 : ℝ))).sub (lack_tends.mul (((tendsto_const_nhds (x := (2 : ℝ))).sub hq).pow 2))).abs.const_mul 4
    convert this using 2
    norm_num
  refine .of_rel ?_ t ?_
  · filter_upwards [close_by, h] with x ⟨a, b, c, d⟩ h
    have : x.1 ^ 2 < q x ^ 2 := pow_lt_pow_left₀ (c.trans_le h) a.le two_ne_zero
    nlinarith
  · filter_upwards [close_by, h] with x ⟨a, b, c, d⟩ h
    have h2 : x.1 ^ 2 < q x ^ 2 := pow_lt_pow_left₀ (c.trans_le h) a.le two_ne_zero
    rw [lack_sq a b]
    have e : q x ^ 2 - x.1 ^ 2 * ((3 - 2 * x.1) / (2 * (2 - x.1) ^ 3)) * (2 - q x) ^ 2 - (q x ^ 2 - 3 / 4 * x.1 ^ 2) =
        x.1 ^ 2 * (3 / 4 - (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) * (2 - q x) ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg x.1)]
    have := abs_nonneg (3 / 4 - (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) * (2 - q x) ^ 2)
    nlinarith

theorem root_alike : Alike region (fun x => root x.1 x.2.1) fun x => dd x.1 x.2.1 := by
  have h := height_alike (q := fun x => x.2.1) (at_corner (by fun_prop) rfl) (Eventually.of_forall fun _ => le_rfl)
  refine h.sqrt.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [close_by] with x ⟨a, b, c, d⟩
  obtain ⟨r1, r2⟩ := root_sq a b c d
  rw [← r1, sqrt_sq r2.le]

theorem over_alike : Alike region (fun x => over_turning √(4 - 2 * x.1) (x.2.1 - x.1) (x.2.2 ^ 2)) fun x =>
    4 * (dd x.1 x.2.1 * (1 / 4) + 1 / 2 * x.2.2 ^ 2) / ((x.2.1 + x.2.2 ^ 2) ^ 2 - 3 / 4 * x.1 ^ 2) := by
  have n1 : Alike region (fun x : ℝ × ℝ × ℝ => 1 / (2 * (2 - x.2.1))) fun _ => 1 / 4 :=
    .const (by norm_num) (at_corner (over_at (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
  have n2 := (root_alike.mul n1).add_mul (c := fun x => side x.1 x.2.1) (h := fun x => x.2.2 ^ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa only [all] using lim (G := fun t => t.2.2.1) (c := 1 / 2) (by fun_prop) (by norm_num)) (Eventually.of_forall fun _ => sq_nonneg _)
  have four : Alike region (fun _ : ℝ × ℝ × ℝ => (4 : ℝ)) fun _ => 4 := .refl (Eventually.of_forall fun _ => by norm_num)
  have low := height_alike (q := fun x => x.2.1 + x.2.2 ^ 2) (at_corner (by fun_prop) (by norm_num))
    (Eventually.of_forall fun x => by nlinarith [sq_nonneg x.2.2])
  refine ((four.mul n2).div low).congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [close_by] with x ⟨a, b, c, d⟩
  rw [over_is a b c d, mul_one_div]

theorem far_alike : Alike region (fun x => far x.1 x.2.1) fun x => (4 * dd x.1 x.2.1 - 2 * x.2.1) / 4 := by
  have hs : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.1) region (𝓝 0) := at_corner (by fun_prop) rfl
  have g1 : Alike region (fun x => gg x.1 x.2.1) fun x => 24 * (x.2.1 + x.1) := by
    refine .of_rel (r := fun x => 16 * (x.2.1 + x.1) + 36 * x.2.1 + 24 * x.1 * x.2.1 + 9 * x.1 * x.2.1 ^ 2) ?_ (at_corner (by fun_prop) (by norm_num)) ?_
    · filter_upwards [inside] with x h; have := h.1; have := h.1.trans h.2; positivity
    · filter_upwards [inside] with x h
      have a := h.1
      have c := h.1.trans h.2
      unfold gg
      generalize x.1 = ν at *
      generalize x.2.1 = s at *
      rw [abs_le]
      have p1 : 0 < s * ν := by positivity
      have p2 : 0 < s ^ 2 * ν := by positivity
      have p3 : 0 < s * ν ^ 2 := by positivity
      have p4 : 0 < s ^ 2 * ν ^ 2 := by positivity
      have p5 : 0 < s ^ 3 * ν := by positivity
      have p6 : 0 < s ^ 2 := by positivity
      have p7 : 0 < ν ^ 2 := by positivity
      constructor <;> nlinarith
  have j1 : Alike region (fun x => jj x.1 x.2.1) fun x => 2 * x.2.1 := by
    have t : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.1 * ((3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) * (2 - x.2.1) ^ 2 + 1)) region (𝓝 0) := by
      have := hs.mul ((lack_tends.mul (((tendsto_const_nhds (x := (2 : ℝ))).sub hs).pow 2)).add_const 1)
      rwa [zero_mul] at this
    refine .of_rel ?_ t ?_
    · filter_upwards [inside] with x h; have := h.1.trans h.2; positivity
    · filter_upwards [close_by] with x ⟨a, b, c, d⟩
      unfold jj
      rw [lack_sq a b]
      have c0 : 0 ≤ (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) := div_nonneg (by linarith) (by have : 0 < 2 - x.1 := by linarith
                                                                                        positivity)
      generalize (3 - 2 * x.1) / (2 * (2 - x.1) ^ 3) = u at *
      have h2 : x.1 ^ 2 ≤ x.2.1 ^ 2 := pow_le_pow_left₀ a.le c.le 2
      have v0 : 0 ≤ u * (2 - x.2.1) ^ 2 := by positivity
      have h3 : x.1 ^ 2 * (u * (2 - x.2.1) ^ 2) ≤ x.2.1 ^ 2 * (u * (2 - x.2.1) ^ 2) := by gcongr
      have h4 : 0 ≤ x.1 ^ 2 * (u * (2 - x.2.1) ^ 2) := by positivity
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x.2.1]
  have m1 : Alike region (fun x => root x.1 x.2.1 * (4 * hole x.1 * (2 - x.2.1)) + jj x.1 x.2.1) fun x => dd x.1 x.2.1 * 4 + 2 * x.2.1 :=
    (root_alike.mul (.const (by norm_num) (lim (G := fun t => 4 * t.1 * (2 - t.2.2.2.2.2.1)) (by fun_prop) (by norm_num)))).add j1
  have k1 : Alike region (fun x => 8 / ((2 - x.1) ^ 3 * (2 - x.2.1) * (2 * hole x.1 * (2 - x.2.1) + root x.1 x.2.1) ^ 2)) fun _ => 1 / 8 :=
    .const (by norm_num) (lim (G := fun t => 8 / ((2 - t.2.2.2.2.1) ^ 3 * (2 - t.2.2.2.2.2.1) * (2 * t.1 * (2 - t.2.2.2.2.2.1) + t.2.1) ^ 2))
      (over_at (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
  have z1 : Alike region (fun x : ℝ × ℝ × ℝ => x.2.1 - x.1) fun x => x.2.1 - x.1 := .refl (by filter_upwards [inside] with x h; linarith [h.2])
  refine ((k1.mul (z1.mul g1)).div m1).congr ?_ ?_
  · filter_upwards [close_by, m1.fpos] with x ⟨a, b, c, d⟩ h
    exact far_is a b c d h
  · filter_upwards [close_by] with x ⟨a, b, c, d⟩
    have P := small_is a c
    have d0 := P.d_pos
    have s0 := P.m_pos
    have d2 : dd x.1 x.2.1 ^ 2 = x.2.1 ^ 2 - 3 / 4 * x.1 ^ 2 := sq_sqrt (by nlinarith)
    rw [eq_div_iff (by positivity)]
    linear_combination 4 * d2

/-- Light close to the horizon of a nearly fastest hole. -/
theorem way_alike : Alike region (fun x => way x.1 x.2.1 x.2.2) fun x => 2 * near x.2.1 (dd x.1 x.2.1) (4 * dd x.1 x.2.1 - 2 * x.2.1) x.2.2 := by
  have two : Alike region (fun _ : ℝ × ℝ × ℝ => (2 : ℝ)) fun _ => 2 := .refl (Eventually.of_forall fun _ => by norm_num)
  have u := far_alike.add_mul
    (c := fun x => side x.1 x.2.1 * (3 * side x.1 x.2.1 * (2 - x.2.1) - side x.1 x.2.1 - 2 * hole x.1) - side x.1 x.2.1 ^ 2 * x.2.2 ^ 2)
    (h := fun x => x.2.2 ^ 2) (by norm_num : (0 : ℝ) < 3 / 4)
    (lim (G := fun t => t.2.2.1 * (3 * t.2.2.1 * (2 - t.2.2.2.2.2.1) - t.2.2.1 - 2 * t.1) - t.2.2.1 ^ 2 * t.2.2.2.2.2.2 ^ 2) (by fun_prop) (by norm_num))
    (Eventually.of_forall fun _ => sq_nonneg _)
  refine ((two.mul over_alike).div u.sqrt).congr ?_ ?_
  · filter_upwards [close_by] with x ⟨a, b, c, d⟩
    unfold way
    rw [under_is a b c d]
  · filter_upwards [close_by] with x ⟨a, b, c, d⟩
    have P := small_is a c
    have e0 := P.e_pos
    have d0 := P.d_pos
    have q := P.under_pos x.2.2
    have d2 : dd x.1 x.2.1 ^ 2 = x.2.1 ^ 2 - 3 / 4 * x.1 ^ 2 := sq_sqrt (by nlinarith)
    have r : √((4 * dd x.1 x.2.1 - 2 * x.2.1) / 4 + 3 / 4 * x.2.2 ^ 2) = √(3 * x.2.2 ^ 2 + (4 * dd x.1 x.2.1 - 2 * x.2.1)) / 2 := by
      rw [show (4 * dd x.1 x.2.1 - 2 * x.2.1) / 4 + 3 / 4 * x.2.2 ^ 2 = (3 * x.2.2 ^ 2 + (4 * dd x.1 x.2.1 - 2 * x.2.1)) / 2 ^ 2 by ring,
        sqrt_div' _ (by norm_num), sqrt_sq (by norm_num)]
    have h : (x.2.1 + x.2.2 ^ 2) ^ 2 - 3 / 4 * x.1 ^ 2 = x.2.2 ^ 4 + 2 * x.2.1 * x.2.2 ^ 2 + dd x.1 x.2.1 ^ 2 := by rw [d2]; ring
    have s0 : 0 < √(3 * x.2.2 ^ 2 + (4 * dd x.1 x.2.1 - 2 * x.2.1)) := sqrt_pos.mpr (by positivity)
    rw [r, h]
    unfold near
    field_simp
    ring

theorem lack_alike : Alike region (fun x => lack x.1) fun x => kk x.1 / 2 := by
  have n : Alike region (fun x : ℝ × ℝ × ℝ => x.1 ^ 2) fun x => x.1 ^ 2 := .refl (by filter_upwards [inside] with x h; have := h.1; positivity)
  refine (n.mul (.const (by norm_num) lack_tends)).sqrt.congr ?_ ?_
  · filter_upwards [close_by] with x ⟨a, b, _, _⟩
    unfold lack
    rw [lack_sq a b]
  · filter_upwards [close_by] with x ⟨a, _, _, _⟩
    have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have k : 0 ≤ kk x.1 / 2 := by unfold kk; positivity
    rw [show x.1 ^ 2 * (3 / 16) = (kk x.1 / 2) ^ 2 by unfold kk; linear_combination -(x.1 ^ 2 / 16) * r3, sqrt_sq k]

/-- How far outside of the edge of the dark light passes. -/
theorem beside_alike : Alike region (fun x => side x.1 x.2.1 - edge x.1) fun x => (2 * x.2.1 - dd x.1 x.2.1 - √3 * kk x.1) / 4 := by
  have n1 : Alike region (fun x : ℝ × ℝ × ℝ => 1 / (2 * (2 - x.2.1))) fun _ => 1 / 4 :=
    .const (by norm_num) (at_corner (over_at (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
  have b := (root_alike.mul n1).add_mul (c := fun x => edge x.1) (h := fun x => x.2.1 - 3 / 4 * x.1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa only [all] using lim (G := fun t => t.2.2.2.1) (c := 1 / 2) (by fun_prop) (by norm_num))
    (by filter_upwards [inside] with x h; linarith [h.1, h.2])
  have z : Alike region (fun x : ℝ × ℝ × ℝ => (x.2.1 - x.1) ^ 2) fun x => (x.2.1 - x.1) ^ 2 :=
    .refl (by filter_upwards [inside] with x h; have := sub_pos.mpr h.2; positivity)
  have t : Alike region (fun x : ℝ × ℝ × ℝ => edge x.1 ^ 2 * ((2 - x.2.1) + (2 - x.1) / 2) / (2 - x.2.1) ^ 2) fun _ => 3 / 16 :=
    .const (by norm_num) (lim (G := fun t => t.2.2.2.1 ^ 2 * ((2 - t.2.2.2.2.2.1) + (2 - t.2.2.2.2.1) / 2) / (2 - t.2.2.2.2.2.1) ^ 2)
      (over_at (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
  refine ((z.mul t).div b).congr ?_ ?_
  · filter_upwards [close_by, b.fpos] with x ⟨a, b, c, d⟩ h
    have m : 0 < 2 - x.2.1 := by linarith
    have n : (2 - x.2.1) ^ 2 ≠ 0 := by positivity
    have e := div_mul_cancel₀ (edge x.1 ^ 2 * ((2 - x.2.1) + (2 - x.1) / 2)) n
    rw [eq_div_iff h.ne']
    refine mul_right_cancel₀ n ?_
    linear_combination beside_is a b c d - (x.2.1 - x.1) ^ 2 * e
  · filter_upwards [close_by] with x ⟨a, b, c, d⟩
    have P := small_is a c
    have d0 := P.d_pos
    have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have k : √3 * kk x.1 = 3 / 2 * x.1 := by unfold kk; linear_combination x.1 / 2 * r3
    have d2 : dd x.1 x.2.1 ^ 2 = x.2.1 ^ 2 - 3 / 4 * x.1 ^ 2 := sq_sqrt (by nlinarith)
    have : 0 < x.2.1 - 3 / 4 * x.1 := by linarith
    rw [eq_div_iff (by positivity), k]
    linear_combination -(1 / 16 : ℝ) * d2

/-- How far light turns, by the law. -/
theorem law_alike : Alike region (fun x => log (1 + √3 * lack x.1 / (side x.1 x.2.1 - edge x.1))) fun x =>
    2 * kk x.1 * whole x.2.1 (kk x.1) (dd x.1 x.2.1) := by
  have three : Alike region (fun _ : ℝ × ℝ × ℝ => √3) fun _ => √3 := .refl (Eventually.of_forall fun _ => sqrt_pos.mpr (by norm_num))
  refine ((three.mul lack_alike).div beside_alike).log.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [close_by] with x ⟨a, b, c, d⟩
  have P := small_is a c
  have k := P.k_pos
  have o := P.out
  unfold whole
  rw [mul_div_cancel₀ _ (by positivity)]
  congr 2
  field_simp
  ring

end BlackHole.Between
