import checks.RestrictedMean
import checks.BoxTails

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}

def cost (a T : ℝ) (μ : SPDE.State) (L : Set (ℝ × ℝ)) (e : ℝ × ℝ) :=
  shiftCost a T L (mass μ * T) e + kernelNorm 1 (translatedDifference (heatBox T μ) e) +
    2 * tail L (heatBox T μ)

lemma heat_tail (hT : 0 ≤ T) (μ : SPDE.State) (hl : MeasurableSet L) :
    Budget volume (Lᶜ.indicator (heatBox T μ)) (tail L (heatBox T μ)) :=
  ⟨ae_of_all _ (indicator_nonneg fun _ _ => heatBox_nn _ _ _),
    (heatBox_budget hT μ).int.indicator hl.compl,(integral_indicator hl.compl).le⟩

variable [IsProbabilityMeasure P]

theorem whole_translation (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T)
    (hl : MeasurableSet L) (hl' : volume L < ∞) (e : ℝ × ℝ) :
    Budget (volume.prod P) (fun p : (ℝ × ℝ) × Ω =>
      |translatedDifference (padded T (R.field d μ) p.2) e p.1|) (cost a T μ L e) := by
  have hs : overlapSet L T e ⊆ L := fun _ h => h.1
  have hm := overlapSet_meas hl T e
  have hb := translation_budget R ha hd μ hT ((measure_mono hs).trans_lt hl')
    (e := e) ((ae_restrict_mem hm).mono fun _ h => ⟨h.2.1.2,h.2.2.2⟩)
  rw [Manuscript.Details.power_after_stopping R ha hd, ENNReal.toReal_mul,ENNReal.toReal_ofReal (mass_nn _),
    ENNReal.toReal_ofReal hT] at hb
  obtain ⟨hn,hi⟩ := fluctMean_budget P hm <| hb.bigger
    (shiftCost_mono ha.1 hs hl' _ _ _ (mul_nonneg (mass_nn μ) hT))
  have h := (hn.add (translation_budget_one (heatBox_budget hT μ).int e)).add
    ((heat_tail hT μ hl).scale (by norm_num : (0:ℝ) ≤ 2))
  exact Budget.prod (increment_meas (padded_meas T (R.field_pred d μ)) e)
    (ae_of_all _ fun _ => abs_nonneg _) h
    (hi.mono fun _ hx => shift_point (R.field_pred d μ) (padded_budget R ha hd μ T) hx)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.heat_tail
#print axioms Manuscript.Mesh.whole_translation

