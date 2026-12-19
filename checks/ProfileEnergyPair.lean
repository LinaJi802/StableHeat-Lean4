import checks.RealizedGroundState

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
open StableHeat.Gap
variable {l a : ℝ} {p q : graph}
variable (P : StableHeat.Profile a)

lemma base_bound (he : Function.Even P.F) : Form.Bounded P.w := by
  refine ⟨P.continuous_w,fun t => ?_⟩
  have h : P.F |t| = P.F t := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht,he]
  rw [abs_of_pos (P.w_pos _)]
  simpa only [StableHeat.Profile.w,h] using P.w_anti self_mem_Ici
    (mem_Ici.mpr (abs_nonneg t)) (abs_nonneg t)

lemma base_ground : Nonempty (Shooting.Ground P.w (γ a)) := by
  obtain ⟨l,_,⟨G⟩⟩ := Shooting.ground_exists P.continuous_w (fun x _ => (P.w_pos x).le) P.w_anti
  rw [← G.toMode.unique P.baseMode]
  exact ⟨G⟩

lemma base_energy (he : Function.Even P.F) : Integrable (StableHeat.energy P.conjF P.conjV) := by
  refine integrate_even ?_ P.baseMode.finite
  intro x
  have e : P.conjV (-x) = -P.conjV x := by
    simp only [StableHeat.Profile.conjV,StableHeat.Profile.flux,he x,P.D_odd he x,neg_sq]
    ring
  have k : P.conjF (-x) = P.conjF x := by
    simp only [StableHeat.Profile.conjF,he x,neg_sq]
  simp only [StableHeat.energy,weight,e,k,neg_sq]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.base_bound
#print axioms Manuscript.Sobolev.base_ground
#print axioms Manuscript.Sobolev.base_energy

