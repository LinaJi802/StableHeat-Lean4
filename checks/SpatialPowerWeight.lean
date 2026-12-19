import checks.HeatPowerMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands Jump

lemma spatial_contraction (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x)
    (hb : Budget volume φ B) : Budget spatialWeight φ B := by
  refine Budget.of_cap hm (ae_of_all _ hn) hb.pos ?_
  rw [weighted_lintegral hm.ennreal_ofReal]
  apply le_trans _ hb.cap
  exact lintegral_mono fun x => mul_le_of_le_one_left (by simp)
    (ENNReal.ofReal_le_one.mpr (ψ_le x))

lemma weighted_power (ha : 0 < a) (hh : 0 < h) (y : ℝ) :
    Budget spatialWeight (fun x => heatTest h x y ^ a) (powerConstant a * heatPow a h) := by
  have hn x : 0 ≤ heatTest h x y ^ a := rpow_nonneg (heat_pos hh _ _).le _
  obtain ⟨hi,he⟩ := heat_power_mass ha hh y
  exact spatial_contraction (by unfold heatTest Heat.K; fun_prop) hn
    ⟨ae_of_all _ hn,hi,he.le⟩

def reflected (a τ h r : ℝ) := heatPow a (Physical.lag τ h r)
def reflectedArea (a τ h : ℝ) := ∫ r in Ioc (0:ℝ) τ, reflected a τ h r

lemma reflected_meas (a τ h : ℝ) : Measurable (reflected a τ h) := by
  unfold reflected Physical.lag heatPow
  fun_prop

lemma reflected_pos (hh : 0 < h) (a τ r : ℝ) : 0 < reflected a τ h r :=
  heatPow_pos a (Physical.lag_pos hh τ r)

lemma reflected_budget (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Budget (volume.restrict (Ioc 0 τ)) (reflected a τ h) (τ^drain a / drain a) := by
  have hi := Physical.reflected_int ha hτ
  have hn : ∀ᵐ r ∂volume.restrict (Ioc 0 τ), r ∈ Ioo 0 τ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hb : Budget (volume.restrict (Ioc 0 τ)) (fun r => heatPow a (τ-r))
      (τ^drain a / drain a) := by
    refine ⟨hn.mono fun r hr => (heatPow_pos a (sub_pos.mpr hr.2)).le,hi,?_⟩
    rw [← intervalIntegral.integral_of_le hτ,intervalIntegral.integral_comp_sub_left,
      sub_self,sub_zero,intervalIntegral.integral_of_le hτ,heatPow_total ha hτ]
  apply hb.mono (reflected_meas a τ h) (ae_of_all _ fun _ => (reflected_pos hh _ _ _).le)
  filter_upwards [hn] with r hr
  have hl : τ-r ≤ Physical.lag τ h r := by rw [Physical.lag_eq hr.2.le]; linarith
  exact rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) hl (by linarith [ha.1] : (1-a)/2 ≤ 0)

lemma reflectedArea_eq (a τ h : ℝ) :
    reflectedArea a τ h = ∫ r in Ioc (0:ℝ) τ, (τ+h-r)^((1-a)/2) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [reflected,Physical.lag_eq hr.2,heatPow]

end Details

end Manuscript

#print axioms Manuscript.Details.spatial_contraction
#print axioms Manuscript.Details.weighted_power
#print axioms Manuscript.Details.reflected_meas
#print axioms Manuscript.Details.reflected_pos
#print axioms Manuscript.Details.reflected_budget
#print axioms Manuscript.Details.reflectedArea_eq

