import checks.FixedHeatEquation
import checks.OffsetWithDrift

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

open SPDE.Dynkin
open scoped ContDiff
variable {b d x : ℝ}

lemma scale_derivatives (hf : Smooth f) (c : ℝ) :
    deriv (fun x => c*f x) = (fun x => c*deriv f x) ∧
    lap (fun x => c*f x) = fun x => c*lap f x := by
  have he := funext fun x => ((hf.diff x).hasDerivAt.const_mul c).deriv
  refine ⟨he,?_⟩
  rw [lap,he]
  exact funext fun x => ((hf.diff' x).hasDerivAt.const_mul c).deriv

lemma scale_smooth (hf : Smooth f) (c : ℝ) : Smooth (fun x => c*f x) := by
  obtain ⟨C,hC,hb⟩ := hf.bounded
  refine ⟨contDiff_const.mul hf.smooth,|c| * C,by positivity,fun x => ?_⟩
  rw [(scale_derivatives hf c).1,(scale_derivatives hf c).2,abs_mul,abs_mul,abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩

lemma scale_halfLap (hf : Smooth f) (c : ℝ) :
    halfLap (fun x => c*f x) = fun x => c*halfLap f x := by
  ext x
  rw [halfLap,(scale_derivatives hf c).2,halfLap]
  ring

lemma smooth_caps (hf : Smooth f) (hn : ∀ x, 0 ≤ f x) :
    ∃ C, Plus C f ∧ Bounded C (halfLap f) := by
  obtain ⟨C,_,hB⟩ := hf.bounded
  refine ⟨C,⟨⟨hf.smooth.continuous.measurable,fun y => (hB y).1⟩,hn⟩,
    measurable_const.mul hf.lap_cont.measurable,fun y => ?_⟩
  rw [halfLap,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (hB y).2.2

end StableHeat.Physical

#print axioms StableHeat.Physical.scale_derivatives
#print axioms StableHeat.Physical.scale_smooth
#print axioms StableHeat.Physical.scale_halfLap
#print axioms StableHeat.Physical.smooth_caps

