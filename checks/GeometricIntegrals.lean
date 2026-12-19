import checks.BracketOrder

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a : ℝ} {φ G f g : ℝ → ℝ}

theorem zoom_pair {Ω : Type*} (u₀ v : Density Ω) (w : Site Ω) (a h z : ℝ) :
    (Manuscript.zoom a h u₀ w z, Manuscript.zoom a h v w z) =
      (h^(1/2-1/(a-1)) * u₀ w.2.1.toNNReal w.2.2 (w.1+√h*z),
       h^(1/2-1/(a-1)) * v w.2.1.toNNReal w.2.2 (w.1+√h*z)) := by
  simp only [Manuscript.zoom,gamma,power,neg_sub]

theorem against_left (k φ : ℝ → ℝ) : against k φ = ∫ z, φ z*k z := by
  unfold against
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem ratio_eq (E : Geometric.Ground a) (k : ℝ → ℝ) (x l : ℝ) :
    jumpFactor a (F a) (weightedGround E.unit) k x l = Geometric.jumpRatio E k (x,l) := rfl

lemma factor_measurable (a : ℝ) (hφ : Measurable φ) (hG : Measurable G) (hf : Measurable f) :
    Measurable (uncurry (jumpFactor a φ G f)) := by
  unfold uncurry jumpFactor
  fun_prop

def squareRate (a : ℝ) (φ G f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  ENNReal.ofReal ((√(jumpFactor a φ G f z.1 z.2) - √(jumpFactor a φ G g z.1 z.2))^2)

theorem discrepancy_iterated (a : ℝ) (hφ : Measurable φ) (hG : Measurable G)
    (hf : Measurable f) (hg : Measurable g) (hp : 0 < against f G * against g G) :
    discrepancy a φ G f g =
      ENNReal.ofReal (exp (-(against f φ+against g φ)/2)*√(against f G*against g G)) *
        ∫⁻ z, ∫⁻ l in Ioi (0:ℝ), squareRate a φ G f g (z,l) ∂levy a ∂volume := by
  have hm : Measurable (squareRate a φ G f g) :=
    (((factor_measurable a hφ hG hf).sqrt.sub
      (factor_measurable a hφ hG hg).sqrt).pow_const 2).ennreal_ofReal
  rw [discrepancy,ite_eq_left hp]
  refine congrArg (_ * ·) ?_
  have he : (levy a).restrict (Ioi 0) = nu a := by
    change (nu a).restrict (Ioi 0) = _
    exact Measure.restrict_eq_self_of_ae_mem (Levy.ae_pos a)
  rw [he]
  exact lintegral_prod (ν := nu a) _ hm.aemeasurable

theorem discrepancy_zero (a : ℝ) (h : against f G * against g G ≤ 0) :
    discrepancy a φ G f g = 0 := ite_eq_right (not_lt.mpr h)

end Details

end Manuscript

#print axioms Manuscript.Details.zoom_pair
#print axioms Manuscript.Details.against_left
#print axioms Manuscript.Details.ratio_eq
#print axioms Manuscript.Details.discrepancy_iterated
#print axioms Manuscript.Details.discrepancy_zero

