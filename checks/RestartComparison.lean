import checks.PointDominant
import checks.FreeRestartError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}

lemma difference_data (hf : Data f) (hg : Data g) : Data (fun x => |f x-g x|) :=
  ⟨(hf.toBB.sub hg.toBB).norm,fun _ => abs_nonneg _⟩

lemma l1_distance (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (hi : Integrable (fun x => |f x-g x|)) (hT : 0 < T) (ht : T ≤ t) (x) :
    dist (functionV a f t x) (functionV a g t x) ≤
      Form.Z / √T * ∫ y, |f y-g y| := by
  rw [Real.dist_eq]
  refine (hf.distance hg ha t x).trans
    ((heat_L1_estimate (difference_data hf hg) hi (hT.trans_le ht) x).trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left Form.Z_pos.le
    (sqrt_pos_of_pos hT) (sqrt_le_sqrt ht)) (integral_nonneg fun _ => abs_nonneg _)

lemma raw_diff (I : Input a L f) (hη : 0 < η) (hd : 0 < d) :
    (fun x => |datum (smoothed L η f) d x - input L f d x|) =
      fun x => |point L (d+η) x - point L d x| := by
  ext x
  rw [smoothed_free I.hL hη I.hf hd.le x,input,add_sub_add_right_eq_sub]
  rfl

lemma raw_distance (I : Input a L f) (hη : 0 < η) (hd : 0 < d)
    (hdT : d < T) (ht : T ≤ t) (x : ℝ) :
    dist (functionV a (datum (smoothed L η f) d) (t-d) x)
      (functionV a (input L f d) (t-d) x) ≤
      Form.Z / √(T-d) * ∫ y, |point L (d+η) y - point L d y| := by
  have h := smoothed_data I.hL hη I.hf
  have hQ := Free.of_function h.toBB h.nn
  rw [← raw_diff I hη hd]
  refine l1_distance I.ha ⟨hQ.bb hd,hQ.nonneg _ hd⟩ (I.data hd) ?_
    (sub_pos.mpr hdT) (sub_le_sub_right ht d) x
  rw [raw_diff I hη hd]
  exact ((point_integrable L (add_pos hd hη)).sub (point_integrable L hd)).abs

end Details

end Manuscript

#print axioms Manuscript.Details.difference_data
#print axioms Manuscript.Details.l1_distance
#print axioms Manuscript.Details.raw_diff
#print axioms Manuscript.Details.raw_distance

