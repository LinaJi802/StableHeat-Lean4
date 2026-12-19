import StableHeat.Success.Necessary

/-! Uniform joint probability bound on a parabolic distance shell. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}

variable {X Y₀ : ℝ → States}
variable {H : Target}

namespace Target

lemma pause_small (H : Target) (i) : H.pause i ≤ grid i^2 := by
  have he := mul_le_of_le_one_right H.time.pos.le
    (rpow_le_one (grid_pos i).le (grid_le i) H.time.delta.le)
  rw [pause,dwell,rpow_add (grid_pos _),rpow_two,mul_left_comm,← mul_assoc]
  calc
    _ = grid i^2 * (H.b*grid i^H.δ) := by ring
    _ ≤ grid i^2 := mul_le_of_le_one_right (sq_nonneg _) (he.trans (H.time.small.trans (by norm_num)))

lemma space (h : grid i < Selection.distance s (y-x)) (hs : 0 ≤ s)
    (ht : s < H.pause i) : grid i ≤ |x-y| := by
  rw [Selection.distance,abs_of_nonneg hs,lt_max_iff,abs_sub_comm y x] at h
  exact (h.resolve_left (not_lt.mpr (Real.sqrt_le_iff.mpr
    ⟨(grid_pos i).le,ht.le.trans (H.pause_small i)⟩))).le

lemma need_bound (H : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (ht : 1/2 ≤ T) (hs : 0 ≤ s) (hr : grid i < Selection.distance s (y-x)) :
    H.level i * ((base a).real (H.need a d x y s T i u v) * H.floor) ≤
      4 * exp 1 * (net u * net v) := by
  have hi := H.duration i
  have hi' := hi.2.trans (show (1:ℝ)/8 ≤ T by linarith only [ht])
  rw [need]
  split
  next h =>
    by_cases he : H.level i ≤ net u
    · have hm := terminal_net (E := {ω | H.level i ≤ net u ∧ H.floor ≤ net (evolve a d v T ω)})
        ha hd hv (hi.1.le.trans hi') H.floor_pos.le (fun _ hw => hw.2)
      exact (mul_le_mul he hm (mul_nonneg measureReal_nonneg H.floor_pos.le) hu.nn).trans
        (le_mul_of_one_le_left (mul_nonneg hu.nn hv.nn)
          (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]))
    rw [show {ω | H.level i ≤ net u ∧ H.floor ≤ net (evolve a d v T ω)} = ∅ from
      eq_empty_of_forall_notMem (fun _ hw => he hw.1),measureReal_empty,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) (mul_nonneg hu.nn hv.nn)
  next h =>
    have hf := H.hl _ (grid_pos i) x
    have hg := H.hl _ (grid_pos i) y
    refine (alert_bound ha hd hu hv hf hg (disjoint_lens (grid_pos i) (space hr hs (not_le.mp h)))
      H.hk.le hi.1.le hi' (H.level_pos i).le H.floor_pos.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) (by norm_num)) (mul_nonneg hu.nn hv.nn)
    unfold pause
    linarith only [H.time.short (Mix.grid_mem i)]

def power (H : Target) := (2+H.δ)*H.β
def factor (H : Target) := (4*exp 1*2^H.power)/(H.z * H.b^H.β * H.floor)
lemma power_pos (H : Target) : 0 < H.power := mul_pos (add_pos two_pos H.time.delta) H.hβ
lemma factor_pos (H : Target) : 0 < H.factor :=
  div_pos (by positivity) (mul_pos (mul_pos H.hz (rpow_pos_of_pos H.time.pos _)) H.floor_pos)

lemma level_eq (H : Target) (i) : H.level i = H.z*H.b^H.β * grid i^H.power := by
  rw [level,pause,dwell,mul_rpow H.time.pos.le (rpow_nonneg (grid_pos i).le _),
    ← rpow_mul (grid_pos _).le,power,mul_assoc]

lemma shell_bound (H : Target) (hr : 0 < r)
    (hi : r ≤ 2*grid i) (hp : 0 ≤ x) (h : H.level i * (x * H.floor) ≤ 4*exp 1*y) :
    x ≤ H.factor * (r ^ (-H.power)) * y := by
  have hc := rpow_le_rpow hr.le hi H.power_pos.le
  rw [mul_rpow two_pos.le (grid_pos _).le] at hc
  rw [H.level_eq] at h
  have he := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (mul_nonneg (mul_nonneg H.hz.le (rpow_nonneg H.time.pos.le H.β)) H.floor_pos.le) hp)
  have hj := mul_le_mul_of_nonneg_left h (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) H.power)
  rw [factor,rpow_neg hr.le,← div_eq_mul_inv,div_div,div_mul_eq_mul_div]
  rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos H.hz (rpow_pos_of_pos H.time.pos _))
    H.floor_pos) (rpow_pos_of_pos hr _))]
  linarith only [he,hj]

end Target
end StableHeat.Cut
