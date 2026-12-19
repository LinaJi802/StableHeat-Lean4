import checks.CutoffDerivativeLemma

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
lemma weak_congr (he : f =ᵐ[volume] g) (hv : v =ᵐ[volume] w) (hd : Weak f v) : Weak g w := by
  intro φ hc hs
  refine (integral_congr_ae ?_).trans ((hd _ hc hs).trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [he] with x hx
    rw [hx]
  filter_upwards [hv] with x hx
  rw [hx]

theorem weak_product (hf : LocallyIntegrable f volume) (hv : LocallyIntegrable v volume)
    (h₁ : Weak f v) (hg : LocallyIntegrable g volume) (hw : LocallyIntegrable w volume)
    (h₂ : Weak g w) :
    Weak (fun x => f x * g x) (fun x => v x * g x + f x * w x) := by
  obtain ⟨F,ha,hb,hc⟩ := representative hf hv h₁
  obtain ⟨G,hd,he,hg⟩ := representative hg hw h₂
  have hp : LocalAC (fun x => F x * G x) := fun R hR => (ha R hR).mul (hd R hR)
  have hq : ∀ᵐ x, HasDerivAt (fun y => F y * G y) (v x * g x + f x * w x) x := by
    filter_upwards [hb,he,hc,hg] with x hu hv hu' hv'
    rw [hu',hv']
    exact hu.mul hv
  exact weak_congr (hc.symm.mul hg.symm) .rfl (weak_of_ac hp hq)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.weak_congr
#print axioms Manuscript.Sobolev.weak_product

