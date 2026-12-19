import checks.TestsAtHeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}

namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

lemma old_charge (ht : t ∈ Icc 0 T) (hd : IntegrableOn dY (Ioc 0 t)) :
    (∫ v in Ioc (0:ℝ) t, dY v) ≤ K*(2*l) := by
  have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hh := H.old_drop.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  refine (integral_mono_ae hd (integrableOn_const (C := K) (by simp)) ?_).trans
    ((time_cap le_rfl ht.1 H.old).trans
      (mul_le_mul_of_nonneg_left (ht.2.trans H.horizon.2) H.old))
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with v hv hu
  exact hv.trans (sub_le_self _ (mul_nonneg H.force.le (H.old_nn _ (Ioc_subset_Icc_self (hs hu)))))

lemma log_charge (ht : t ∈ Icc 0 T) (hd : IntegrableOn dL (Ioc (l/2) t)) :
    (∫ v in Ioc (l/2) t, dL v) ≤ k*(20*l) := by
  have hs : Ioc (l/2) t ⊆ Ioc (l/2) T := Ioc_subset_Ioc_right ht.2
  have hh := H.log_drop.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hl : 0 ≤ l/2 := by linarith [H.large]
  obtain ⟨hj,hc⟩ := H.cost_bound ht
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioc (l/2) t) := integrableOn_const (by simp)
  have h₂ := (h₁.add hj).const_mul k
  have hm : (∫ v in Ioc (l/2) t, dL v) ≤ ∫ v in Ioc (l/2) t, k*(1+j v) := by
    refine integral_mono_ae hd h₂ ?_
    filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with v hv hu
    have hp := H.log_nn v ⟨hl.trans hu.1.le,hu.2.trans (ht.2.trans (le_max_right _ _))⟩
    exact hv.trans (sub_le_self _ (by positivity))
  rw [integral_const_mul,integral_add h₁ hj] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ H.log)
  unfold acc at hc
  linarith only [unit_cap hl ht.1,hc,ht.2,H.horizon.2]

end WindowControl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.WindowControl.old_charge
#print axioms StableHeat.Growth.Sampling.WindowControl.log_charge

