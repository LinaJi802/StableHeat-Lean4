import StableHeat.Stay.Ceiling

/-! Smooth spatial tests of disjoint support, with a common bound on the heat generator. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base cutoff
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}


structure Mask (f : ℝ → ℝ) (L : ℝ) : Prop where
  reg : Smooth f
  nn : ∀ y, 0 ≤ f y
  le : ∀ y, f y ≤ 1
  curvature : ∀ y, |lap f y| ≤ L

namespace Mask
variable (hf : Mask f L)
include hf
lemma data : Data f := ⟨hf.reg.bb,hf.nn⟩
lemma pos : 0 ≤ L := (abs_nonneg _).trans (hf.curvature 0)
lemma mass (ho : (ν : Measure ℝ) ≤ μ) :
    difference μ ν f ∈ Icc 0 (SPDE.mass μ - SPDE.mass ν) :=
  ⟨Growth.nonneg ho hf.data,(diff_bound ho hf.reg.bb hf.le).trans_eq (one_mul _)⟩
lemma movement (ht : 0 ≤ t) (x : ℝ) : |P t f x - f x| ≤ L*t := by
  rw [← hf.reg.heat_increment ht]
  have he (s) : |1/2 * P s (lap f) x| ≤ L := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (P_bound hf.curvature _ _)
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const L)
      (ae_of_all _ he)).trans_eq (by simp [Real.volume_real_Ioc,ht,mul_comm]))

lemma transported (ho : (ν : Measure ℝ) ≤ μ) (ht : 0 ≤ t) :
    difference μ ν (P t f) ≤ difference μ ν f + L*t*(SPDE.mass μ-SPDE.mass ν) := by
  have he := diff_bound ho ((hf.reg.bb.propagate t).sub hf.reg.bb)
    (fun y => (le_abs_self _).trans (hf.movement ht y))
  have hsub (u : State) : eval u (fun y => P t f y - f y) = eval u (P t f) - eval u f :=
    integral_sub (hf.reg.bb.propagate _).integrable hf.reg.bb.integrable
  rw [difference,hsub,hsub] at he
  unfold difference
  linarith only [he]
end Mask

def lens (r x y : ℝ) := cutoff (r/8) (y-x)
lemma lens_one (hr : 0 < r) (x) : lens r x x = 1 := by
  rw [lens,sub_self,cutoff_one (by positivity) (by rw [abs_zero]; positivity)]
lemma lens_zero (hr : 0 < r) (h : r/4 ≤ |y-x|) : lens r x y = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (show 0 < r/8 by positivity),
    le_div_iff₀ (by positivity)]
  change 2*(r/8) ≤ |y-x|
  linarith
lemma disjoint_lens (hr : 0 < r) (hs : r ≤ |x-y|) (z) : lens r x z * lens r y z = 0 := by
  rcases le_or_gt (r/4) |z-x| with h|h
  · rw [lens_zero hr h,zero_mul]
  have hi : r/4 ≤ |z-y| := by linarith [abs_sub_le x z y,abs_sub_comm x z]
  rw [lens_zero hr hi,mul_zero]

lemma lens_test (hr : 0 < r) (x) : Test (lens r x) := by
  refine ⟨(cutoff_test (by positivity : 0 < r/8)).1.comp (contDiff_id.sub (contDiff_const (c := x))),?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := x-r/4) (b := x+r/4)) fun y hy => ?_
  apply lens_zero hr
  by_contra! h
  exact hy ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

lemma lens_lap (hr : 0 < r) (x y) : lap (lens r x) y = lap (cutoff (r/8)) (y-x) := by
  have h := (cutoff_test (by positivity : 0 < r/8)).smooth
  have e : deriv (lens r x) = fun z => deriv (cutoff (r/8)) (z-x) := by
    ext z
    simpa only [mul_one] using! ((h.diff _).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const x)).deriv
  rw [lap,e,lap]
  simpa only [mul_one] using! ((h.diff' _).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const x)).deriv

def Lenses (C : ℝ) := ∀ r > 0, ∀ x, Mask (lens r x) (C/r^2)
lemma lenses : ∃ C > 0, Lenses C := by
  obtain ⟨C,hC,h⟩ := cutoff_bound
  refine ⟨64*C+1,by positivity,fun r hr x => ⟨(lens_test hr _).smooth,fun _ => cutoff_nn ..,
    fun _ => cutoff_le ..,fun y => ?_⟩⟩
  rw [lens_lap hr]
  refine (h _ (by positivity) _).trans ?_
  field_simp
  linarith

lemma mlens {E : Type*} [MeasurableSpace E] {u v : E → ℝ} (r)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun e => lens r (u e) (v e) :=
  bump_test.1.continuous.measurable.comp ((hv.sub hu).div_const (r/8))

end StableHeat.Cut

