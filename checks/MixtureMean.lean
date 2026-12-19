import checks.ControlCharges

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {I Ω : Type*} [i : MeasurableSpace I] [m : MeasurableSpace Ω]
  {ν : Measure I} {Q : I → Measure Ω} {Λ : Measure (I × Ω)} {w : I → ℝ≥0∞}
  {F : I × Ω → ℝ≥0∞} {A : Set (I × Ω)} {Y : I × Ω → ℝ}

namespace WeightedLaw
variable (H : WeightedLaw Λ ν w Q)
include H

variable {V : I × Ω → ℝ}


omit H m in
lemma split_zero {X : I → ℝ} (h : Centered ν X) :
    (∫⁻ x, ENNReal.ofReal (X x) ∂ν) = ∫⁻ x, ENNReal.ofReal (-X x) ∂ν := by
  have he := h.zero
  rw [surplus_integral h.int,sub_eq_zero] at he
  have hp := (surplus_int h.int.aemeasurable).mp h.int.pos_part
  have hn := (surplus_int h.int.neg.aemeasurable).mp h.int.neg.pos_part
  exact (ENNReal.toReal_eq_toReal_iff' hp hn).mp he

theorem center (hm : AEMeasurable Y Λ) (hi : Integrable V Λ)
    (hl : ∀ᵐ p ∂Λ, -V p ≤ Y p)
    (hc : ∀ᵐ x ∂ν, Centered (Q x) (fun y => Y (x,y))) : Centered Λ Y := by
  have he : (∫⁻ p, ENNReal.ofReal (Y p) ∂Λ) = ∫⁻ p, ENNReal.ofReal (-Y p) ∂Λ := by
    refine (H.rule hm.ennreal_ofReal).1.trans (Eq.trans ?_ (H.rule hm.neg.ennreal_ofReal).1.symm)
    apply lintegral_congr_ae
    filter_upwards [hc] with x hx
    exact congrArg (w x * ·) (split_zero hx)
  have hn : Integrable (surplus (-Y)) Λ := by
    apply hi.abs.mono' (hm.neg.max aemeasurable_const).aestronglyMeasurable
    filter_upwards [hl] with p hp
    simp only [Real.norm_eq_abs,Pi.neg_apply,abs_of_nonneg (le_max_right (-Y p) 0)]
    exact max_le ((show -Y p ≤ V p by linarith only [hp]).trans (le_abs_self _)) (abs_nonneg _)
  have hp := (surplus_int hm).mpr (he.trans_ne ((surplus_int hm.neg).mp hn))
  have hg : Integrable Y Λ := by
    rw [surplus_decomp Y]
    exact hp.sub hn
  exact ⟨hg,by rw [surplus_integral hg,he,sub_self]⟩

end WeightedLaw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.split_zero
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightedLaw.center

