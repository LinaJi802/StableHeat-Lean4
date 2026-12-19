import checks.GaussianTestSeparation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}

theorem mul_bound (hV : Bounded V) (x : Space) (t : ℝ) :
    ‖V t * x t‖ ≤ V 0 * ‖x t‖ := by
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hV.bound _) (norm_nonneg _)

lemma product_mem (hV : Bounded V) (x : Space) : MemLp (fun t => V t * x t) 2 m :=
  (Lp.memLp x).of_le_mul (hV.continuous.measurable.aestronglyMeasurable.mul
    (Lp.memLp x).aestronglyMeasurable) (ae_of_all _ (mul_bound hV x))

def multiply (hV : Bounded V) : Space →ₗ[ℝ] Space where
  toFun x := entry (product_mem hV x)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [entry_ae (product_mem hV (u+v)),Lp.coeFn_add u v,
      Lp.coeFn_add (entry (product_mem hV u)) (entry (product_mem hV v)),
      entry_ae (product_mem hV u),entry_ae (product_mem hV v)] with t h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,Pi.add_apply,h₄,h₅,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [entry_ae (product_mem hV (c • u)),Lp.coeFn_smul c u,
      Lp.coeFn_smul c (entry (product_mem hV u)),
      entry_ae (product_mem hV u)] with t h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₄,mul_left_comm]

def potential (hV : Bounded V) : Space →L[ℝ] Space :=
  (multiply hV).mkContinuous (V 0) (fun x => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [entry_ae (product_mem hV x)] with t ht
    exact le_trans (congrArg norm ht).le (mul_bound hV x t))

lemma potential_ae (hV : Bounded V) (x : Space) :
    ⇑(potential hV x) =ᵐ[m] fun t => V t * x t :=
  entry_ae (product_mem hV x)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.product_mem
#print axioms Manuscript.Sobolev.potential
#print axioms Manuscript.Sobolev.potential_ae

