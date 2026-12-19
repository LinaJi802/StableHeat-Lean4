import checks.TwoPowerTails

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {δ : ℝ}

lemma threshold_lower (a : ℝ) (hd : 0 < δ) :
    EqOn (fun ξ : ℝ => B⁻¹ * ξ^(1+Qr a-a))
      (fun ξ => ξ^(-a)*threshold a B ξ) (Ioc δ B) := by
  intro ξ hξ
  have hp := hd.trans hξ.1
  change B⁻¹ * ξ^(1+Qr a-a) = ξ^(-a)*threshold a B ξ
  rw [threshold,ite_eq_left hξ.2,sub_eq_add_neg,Real.rpow_add hp]
  ring

lemma threshold_upper (a : ℝ) (hB : 0 < B) :
    EqOn (fun ξ : ℝ => ξ^(Qr a-a))
      (fun ξ => ξ^(-a)*threshold a B ξ) (Ioi B) := by
  intro ξ hξ
  have hp := hB.trans hξ
  change ξ^(Qr a-a) = ξ^(-a)*threshold a B ξ
  rw [threshold,ite_eq_right (not_le_of_gt hξ),sub_eq_add_neg,Real.rpow_add hp,mul_comm]

theorem threshold_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hl : δ ≤ B) :
    Budget (volume.restrict (Ioi δ)) (fun ξ => ξ^(-a)*threshold a B ξ) (tierIntegral a δ B) := by
  have hm : ContinuousOn (fun ξ => ξ^(1+Qr a-a)) (Icc δ B) :=
    continuousOn_id.rpow_const fun _ h => Or.inl (hd.trans_le h.1).ne'
  have h₁ := ((hm.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).const_mul B⁻¹
  have h₂ := integrableOn_Ioi_rpow_of_lt
    (show Qr a-a < -1 by linarith [Q_lt ha]) (hd.trans_le hl)
  have hi := IntegrableOn.congr_fun h₁ (threshold_lower a hd) measurableSet_Ioc
  have hj := h₂.congr_fun (threshold_upper a (hd.trans_le hl)) measurableSet_Ioi
  have hs : Disjoint (Ioc δ B) (Ioi B) :=
    Set.disjoint_left.mpr (fun _ h g => not_lt_of_ge h.2 g)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ' := hd.trans hξ
    exact mul_nonneg (rpow_nonneg hξ'.le _) (threshold_nn a (hd.trans_le hl) hξ')
  · rw [← Ioc_union_Ioi_eq_Ioi hl]
    exact hi.union hj
  rw [← Ioc_union_Ioi_eq_Ioi hl,setIntegral_union hs measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc (threshold_lower a hd).symm,
    setIntegral_congr_fun measurableSet_Ioi (threshold_upper a (hd.trans_le hl)).symm,
    integral_const_mul,tierIntegral]

end Details

end Manuscript

#print axioms Manuscript.Details.threshold_lower
#print axioms Manuscript.Details.threshold_upper
#print axioms Manuscript.Details.threshold_budget
