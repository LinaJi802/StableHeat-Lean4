import checks.InteriorKernel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Cut Cloud Heat Levy
variable {a d T t s r b x y h : ℝ} {μ η : SPDE.State} {ω : World} {p : Mark}

def shot (a d : ℝ) (μ : SPDE.State) (t x b : ℝ) :=
  reward a d μ 0 b (interiorK t x)

lemma shot_nn (a d μ t x b ω p) : 0 ≤ shot a d μ t x b ω p := by
  unfold shot reward
  split
  · exact mul_nonneg (size_nn _ _ _ _ _) (interiorK_nn _ _ _ _)
  exact le_rfl

lemma shot_aware (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State) (ht : 0 < t) (x) :
    Aware a (shot a d μ t x t) := by
  have hm := mreward a d μ 0 t (interiorK_meas t x)
  refine ⟨hm,?_,?_⟩
  · intro ω p q h
    simp only [shot,reward,Cut.size,bill,pay,limit_before a d μ ω _ _ q h]
  have hk := kill_pos ha hd
  have hi := Budget.constant (volume.restrict (Ioc (0:ℝ) t)) (mul_nonneg hk.le (M_nn ht x μ))
  refine (estimated ha hd μ hm (shot_nn a d μ t x t) le_rfl
    (reward_time _ _ _ _ _ _) hi (F := fun r y => kill a d * interiorK t x r y)
    (fun _ _ _ => mul_nonneg hk.le (interiorK_nn _ _ _ _)) ?_ ?_).int
  · intro r hr
    exact ((interiorK_budget μ hr.1 hr.2 x).scale hk.le).transfer
      (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  · intro r hr y ω
    have hu := density_nn a d μ r ω y
    obtain ⟨hj,he⟩ := mean_real ha hd hu
    have hh : Budget (nu a) (J a d (density a d μ r ω y)) (kill a d * density a d μ r ω y) :=
      ⟨ae_of_all _ (J_nn _ _ _),hj,he.le⟩
    refine ((hh.scale (interiorK_nn t x r y)).bigger (le_of_eq (by ring))).transfer ?_
    exact ae_of_all _ fun z => by
      simp only [reward,ite_eq_left hr,size_J (zero_lt_one.trans ha.1) hd.le,mul_comm]

end Details

end Manuscript

#print axioms Manuscript.Details.shot_nn
#print axioms Manuscript.Details.shot_aware

