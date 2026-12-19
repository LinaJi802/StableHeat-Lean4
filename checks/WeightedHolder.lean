import checks.SpatialPowerWeight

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

variable {ν : Measure ℝ}

lemma power_mem (ha : 0 < a) (hf : Integrable φ ν) (hn : ∀ᵐ y ∂ν, 0 ≤ φ y) :
    MemLp (fun y => (φ y)^a⁻¹) (ENNReal.ofReal a) ν := by
  rw [← integrable_norm_rpow_iff (hf.aemeasurable.pow_const _).aestronglyMeasurable
    (by simp [ha]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.le]
  exact hf.congr (hn.mono fun _ hy =>
    (by dsimp only; rw [Real.norm_of_nonneg (rpow_nonneg hy _),rpow_inv_rpow hy ha.ne']))

lemma weighted_holder [IsFiniteMeasure ν] (ha : 1 < a) (hf : Budget ν φ B) :
    Budget ν (fun x => φ x ^ (1/a)) (B^(1/a) * ν.real univ^(1-1/a)) := by
  let q := (1 - 1/a)⁻¹
  have hp := zero_lt_one.trans ha
  have hq : 0 < q := inv_pos.mpr (sub_pos.mpr ((div_lt_one hp).mpr ha))
  have hd : q⁻¹ = 1 - 1/a := inv_inv _
  have ha' : Real.HolderConjugate a q :=
    Real.holderConjugate_iff.mpr ⟨ha,by rw [hd,one_div]; ring⟩
  have hi := power_mem hp hf.int hf.nn
  have hm := ae_of_all ν fun _ => (zero_le_one : (0:ℝ) ≤ 1)
  have hj := power_mem hq (integrable_const _) hm
  have := ha'.ennrealOfReal
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg ha'
    (hf.nn.mono fun _ hy => rpow_nonneg hy _) (hm.mono fun _ hy => rpow_nonneg hy _) hi hj
  rw [integral_congr_ae (hf.nn.mono fun _ hy => rpow_inv_rpow hy hp.ne'),
    integral_congr_ae (hm.mono fun _ hy => rpow_inv_rpow hy hq.ne'),one_div,one_div,hd] at hu
  simp only [one_rpow,mul_one,integral_const,smul_eq_mul] at hu
  simp only [one_div] at hu ⊢
  refine ⟨hf.nn.mono fun _ hy => rpow_nonneg hy _,?_,hu.trans ?_⟩
  · exact (hi.integrable_mul hj).congr (ae_of_all _ fun _ => by simp)
  · refine mul_le_mul_of_nonneg_right
      (rpow_le_rpow (integral_nonneg_of_ae hf.nn) hf.le (by positivity))
      (rpow_nonneg measureReal_nonneg (1 - a⁻¹))

end Details

end Manuscript

#print axioms Manuscript.Details.power_mem
#print axioms Manuscript.Details.weighted_holder

