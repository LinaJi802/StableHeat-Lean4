import checks.WholeTranslation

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

def variation (P : Measure Ω) (U : Ω → ℝ × ℝ → ℝ) (e : ℝ × ℝ) :=
  ∫⁻ z, ∫⁻ w, ENNReal.ofReal (|translatedDifference (U w) e z|) ∂P ∂volume

lemma small_cost (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (μ : SPDE.State) (hε : 0 < ε) :
    ∃ n, ∀ᶠ e in 𝓝 0, cost a T μ (box n) e < ε := by
  have hi := (heatBox_budget hT μ).int
  obtain ⟨n,hn⟩ := ((tail_zero hi).eventually (gt_mem_nhds (half_pos hε))).exists
  have he := translation_limit_one (memLp_one_iff_integrable.mpr hi)
  have ht := ((shiftCost_limit ha hT (box n) (mass μ * T)).add he).add_const
    (2 * tail (box n) (heatBox T μ))
  change tail (box n) (heatBox T μ) < ε/2 at hn
  exact ⟨n,ht.eventually (gt_mem_nhds (by linarith))⟩

theorem common_modulus [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (μ : SPDE.State) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0 : ℝ × ℝ), ∀ d > 0,
      variation P (padded T (R.field d μ)) e ≤ ENNReal.ofReal ε := by
  obtain ⟨n,hn⟩ := small_cost ha hT μ hε
  filter_upwards [hn] with e he d hd
  have hb := (whole_translation R ha hd μ hT (box_meas n) (box_finite n) e).cap
  rw [lintegral_prod _ (increment_meas (padded_meas T (R.field_pred d μ)) e).ennreal_ofReal.aemeasurable] at hb
  exact hb.trans (ENNReal.ofReal_le_ofReal he.le)

lemma one_variation [IsProbabilityMeasure P] (hf : Integrable f) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0 : ℝ × ℝ), variation P (fun _ => f) e ≤ ENNReal.ofReal ε := by
  filter_upwards [(translation_limit_one (memLp_one_iff_integrable.mpr hf)).eventually
    (gt_mem_nhds hε)] with e he
  simpa only [variation,lintegral_const,measure_univ,mul_one] using!
    (translation_budget_one hf e).cap.trans (ENNReal.ofReal_le_ofReal (le_of_lt he))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.small_cost
#print axioms Manuscript.Mesh.common_modulus
#print axioms Manuscript.Mesh.one_variation

