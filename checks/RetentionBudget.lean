import checks.CostOfRetention

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Integrating the lower cost on Bᵤ. For this last use, already the
pathwise part of (4.13) pertaining to 1+J suffices. -/
open Classical

namespace Windows
variable {Ω : Type*} (Q : Windows Ω)

lemma kept_range (a b L M w u) : Q.kept a b L M w u ∈ Icc (0:ℝ) 1 :=
  retained_range _ _ _ _ _ _ _ _ _ _

lemma kept_time {w : Ω} {u M : ℝ} (h : 0 < Q.kept a b L M w u) : u < Q.T w := by
  unfold kept retained at h
  split at h
  next he => exact he.1.2.1
  exact (lt_irrefl _ h).elim

end Windows

variable {Ω : Type*} {Q : Windows Ω} {w₀ : Ω} {M B : ℝ}
  {dY dL : ℝ → ℝ}

lemma kept_charge (hL : 0 ≤ L) (hb : 1 < b) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : WindowControl l (Q.T w₀) c B k (Q.Y w₀) (Q.logPi w₀) (Q.J w₀) dY dL)
    (hu : ∀ᵐ u ∂volume, u ∈ Ico 0 (Q.T w₀) → 0 < Q.kept a b L M w₀ u →
      costConstant a * costScale a δ b ≤ 1 + Q.J w₀ u) :
    costConstant a * costScale a δ b * (∫ u, Q.kept a b L M w₀ u ∂days l L) ≤ 20*l := by
  let A := Ioc (l/2) (Q.T w₀)
  let F := A.indicator (consume (Q.J w₀))
  have hF : Integrable F := (consumed_int hc.cost_int).integrable_indicator measurableSet_Ioc
  have hn : 0 ≤ᵐ[volume] F := by
    have hj := (ae_restrict_iff' measurableSet_Ioc).mp hc.cost_nn
    filter_upwards [hj] with u h
    by_cases ht : u ∈ A
    · exact (add_nonneg zero_le_one (h ht)).trans_eq (indicator_of_mem ht (consume (Q.J w₀))).symm
    exact le_of_eq (indicator_of_notMem ht _).symm
  have hp := mul_pos (cost_pos ha) (costScale_pos hb a δ)
  have hy : 0 ≤ᵐ[days l L] fun u =>
      costConstant a * costScale a δ b * Q.kept a b L M w₀ u :=
    ae_of_all _ fun u => mul_nonneg hp.le (Q.kept_range _ _ _ _ _ u).1
  rw [← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg hy hF.integrableOn ?_)
    ((setIntegral_le_integral hF hn).trans ?_)
  · filter_upwards [days_in l L,ae_restrict_of_ae hu,ae_restrict_of_ae hn] with u ht hh hf
    have hr := Q.kept_range a b L M w₀ u
    rcases hr.1.eq_or_lt with he|he
    · rw [← he,mul_zero]; exact hf
    have ht' := Q.kept_time he
    have hm : u ∈ A := ⟨by linarith [ht.1],ht'.le⟩
    rw [show F u = 1+Q.J w₀ u from indicator_of_mem hm _]
    exact (mul_le_of_le_one_right hp.le hr.2).trans (hh ⟨by linarith [hc.large,ht.1],ht'⟩ he)
  unfold F A
  rw [integral_indicator measurableSet_Ioc]
  exact hc.consumed

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Windows.kept_time
#print axioms StableHeat.Growth.Sampling.kept_charge

