import checks.ChangeOfHilbertSpace

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma onto_flat : Surjective push := by
  intro y
  have h : MemLp (ungauge y) 2 m :=
    (ungauge_mem_iff (Lp.stronglyMeasurable y).measurable).mpr (Lp.memLp y)
  refine ⟨entry h,Lp.ext ((toFlat_ae (entry h)).trans ?_)⟩
  filter_upwards [entry_vol h] with t ht
  rw [gauge,ht,ungauge,mul_inv_cancel_left₀ (root_pos t).ne']

def U : Space ≃ₗᵢ[ℝ] Flat := LinearIsometryEquiv.ofSurjective push onto_flat

lemma U_ae (x : Space) : ⇑(U x) =ᵐ[volume] gauge x := toFlat_ae x

lemma U_symm_ae (y : Flat) : ⇑(U.symm y) =ᵐ[m] ungauge y := by
  have h := U_ae (U.symm y)
  rw [U.apply_symm_apply] at h
  apply gauss_event
  filter_upwards [h] with t ht
  rw [ungauge,ht,gauge,inv_mul_cancel_left₀ (root_pos t).ne']

theorem U_density (x : Space) :
    ⇑(U x) =ᵐ[volume] fun t => √(gaussianPDFReal 0 1 t) * x t := by
  filter_upwards [U_ae x] with t ht
  rw [ht,gauge,root_eq]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.onto_flat
#print axioms Manuscript.Sobolev.U
#print axioms Manuscript.Sobolev.U_ae
#print axioms Manuscript.Sobolev.U_symm_ae
#print axioms Manuscript.Sobolev.U_density

