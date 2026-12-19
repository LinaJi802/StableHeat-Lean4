import checks.ContinuousQuantile
import StableHeat.Randomized.Coins

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (chart quant left mid half offset half_end left_pos radius_pos)
open Selection.Randomized (fullBand fullBand_eq)
variable {a w z : ℝ} {J : ℕ}

lemma rank_cdf_event (ha : 0 < a) (J) (hw : w ∈ Ico (0:ℝ) 1) :
    rank a J ⁻¹' Iic w ∩ band a J = Icc (radius a J) (quantile a J w) := by
  have hu := (inverse_right ha J hw).1
  have hv : w ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hw
  ext z
  constructor
  · rintro ⟨hz,h⟩
    have he := (quantile_order ha J).monotoneOn (Ico_subset_Icc_self (rank_mem ha h))
      hv (show rank a J z ≤ w from hz)
    exact ⟨h.1,by rwa [inverse_left ha h] at he⟩
  intro hz
  have h : z ∈ band a J := ⟨hz.1,hz.2.trans_lt hu.2⟩
  refine ⟨show rank a J z ≤ w from le_of_not_gt fun h' => ?_,h⟩
  have he := quantile_order ha J hv (Ico_subset_Icc_self (rank_mem ha h)) h'
  rw [inverse_left ha h] at he
  exact he.not_ge hz.2

lemma uniform_cdf (hw : w ∈ Ico (0:ℝ) 1) :
    Selection.Randomized.uniform (Iic w) = ENNReal.ofReal w := by
  have he : Iic w ∩ Ioo (0:ℝ) 1 = Ioc 0 w :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hw.2⟩⟩
  rw [Selection.Randomized.uniform,Measure.restrict_apply measurableSet_Iic,he,
    Real.volume_Ioc,sub_zero]

lemma band_total (ha : a ∈ Ioo (1:ℝ) 2) (J) :
    nu a (band a J) = levy a (Icc (radius a J) (2*radius a J)) := by
  have h : nu a {2*radius a J} = 0 := (band_law ha J).2.2.1
  apply measure_congr
  filter_upwards [ae_iff.mpr (show nu a {z | ¬ z ≠ 2*radius a J} = 0 by simpa)] with z hz
  simp only [band,mem_Ico,mem_Icc]
  exact and_congr Iff.rfl (lt_iff_le_and_ne.trans (and_iff_left hz))

end Marks

end Manuscript

#print axioms Manuscript.Marks.rank_cdf_event
#print axioms Manuscript.Marks.uniform_cdf
#print axioms Manuscript.Marks.band_total

