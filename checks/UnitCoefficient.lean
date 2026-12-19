import checks.ChordConvexity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)
open SPDE.Dynkin

lemma coefficient_ordered (ha : 1 < a) (hv : 0 ≤ v) (h : v ≤ u) (hw : 0 < u+v) :
    coeff a u v ≤ (u+v)^(1-a)*|u-v|^a := by
  have ha' := zero_lt_one.trans ha
  have hu := hv.trans h
  have hp : 0 ≤ u-v := sub_nonneg.mpr h
  have hr : 1/a ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one ha').mpr ha.le⟩
  have ht : (u-v)/(u+v) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hw).mpr (by linarith)⟩
  have hh := chord_le hr ht
  have e₁ : (1+(u-v)/(u+v))/2 = u/(u+v) := by field_simp; ring
  have e₂ : (1-(u-v)/(u+v))/2 = v/(u+v) := by field_simp; ring
  rw [chord,e₁,e₂,div_rpow hu hw.le,div_rpow hv hw.le,← sub_div] at hh
  have he : root a u-root a v ≤ (u-v)/(u+v)*root a (u+v) :=
    (div_le_iff₀ (show 0 < root a (u+v) from rpow_pos_of_pos hw _)).mp hh
  have hn := sub_nonneg.mpr (root_mono ha' hv h)
  rw [coeff,abs_of_nonneg hn,abs_of_nonneg hp]
  refine (rpow_le_rpow hn he ha'.le).trans_eq ?_
  rw [mul_rpow ht.1 (root_nonneg a hw.le),root_pow ha' hw.le,div_rpow hp hw.le,
    rpow_sub hw,rpow_one]
  ring

theorem coefficient_one (ha : 1 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    coeff a u v ≤ min |u-v| ((u+v)^(1-a)*|u-v|^a) := by
  refine le_min (coeff_le ha hu hv) ?_
  rcases (add_nonneg hu hv).eq_or_lt with hw|hw
  · have hz := coeff_sum ha hu hv
    exact (hz.trans hw.ge).trans (by positivity)
  rcases le_total v u with h|h
  · exact coefficient_ordered ha hv h hw
  rw [coeff_symm,abs_sub_comm,add_comm]
  exact coefficient_ordered ha hu h (by linarith)

end Details

end Manuscript

#print axioms Manuscript.Details.coefficient_ordered
#print axioms Manuscript.Details.coefficient_one

