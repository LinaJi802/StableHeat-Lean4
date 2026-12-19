import checks.DeficitByEnergy
import checks.SpectralProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
theorem profile_def (ha : a ∈ Ioo (1:ℝ) 2) : Manuscript.Profile a f ↔ f = StableHeat.F a := by
  constructor
  · rintro ⟨V,hV,hf⟩
    ext x
    apply tendsto_nhds_unique (hf x)
    apply (actual_point_limit ha x).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact congrFun ((positive_point ha L hL.le).2.2 _ (hV L hL) 1 zero_lt_one).symm x
  · rintro rfl
    exact ⟨pointV a,fun L hL => (positive_point ha L hL.le).1,actual_point_limit ha⟩

theorem form_values (ha : a ∈ Ioo (1:ℝ) 2) : energies a = Form.values (StableHeat.W a) := by
  ext r
  constructor
  · rintro ⟨F,g,v,hF,hg,hv,hd,hn,he⟩
    rw [(profile_def ha).mp hF] at he
    exact ⟨g,v,⟨hg,hv,hd⟩,hn,energy_eq.symm.trans he⟩
  · rintro ⟨g,v,h,hn,he⟩
    exact ⟨StableHeat.F a,g,v,(profile_def ha).mpr rfl,h.f_mem,h.v_mem,h.weak,hn,
      energy_eq.trans he⟩

lemma raw_lambda (ha : a ∈ Ioo (1:ℝ) 2) : Manuscript.Λ a = Lambda a := by
  rw [Manuscript.Λ,form_values ha]
  rfl

lemma raw_rho (ha : a ∈ Ioo (1:ℝ) 2) : rho a = ρ a (Lambda a) := by
  rw [rho,raw_lambda ha]
  rfl

lemma raw_rate (ha : a ∈ Ioo (1:ℝ) 2) : rate a = StableHeat.q a (Lambda a) := by
  rw [rate,raw_rho ha]
  rfl

theorem raw_simplicity (ha : a ∈ Ioo (1:ℝ) 2) : LowestSimple a (StableHeat.F a) := by
  unfold LowestSimple
  rw [form_values ha,raw_lambda ha]
  obtain ⟨hl,g,v,hg,hn,he,hp,hc,hs⟩ := ground_simple ha
  refine ⟨hl,g,v,unit_iff.mpr ⟨hg,hn⟩,energy_eq.trans he,hp,hc,?_⟩
  intro f w h hw
  obtain ⟨hf,hn'⟩ := unit_iff.mp h
  exact hs f w hf hn' (energy_eq.symm.trans hw)

end Projection

end Manuscript

#print axioms Manuscript.Projection.profile_def
#print axioms Manuscript.Projection.form_values
#print axioms Manuscript.Projection.raw_lambda
#print axioms Manuscript.Projection.raw_rho
#print axioms Manuscript.Projection.raw_rate
#print axioms Manuscript.Projection.raw_simplicity

