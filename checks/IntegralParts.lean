import checks.SignedRoll

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {Ω Ψ : Type*} [m : MeasurableSpace Ω] [p : MeasurableSpace Ψ]
    {Q : Measure Ω} {Λ : Measure Ψ} {X : Ω → ℝ} {Y : Ψ → ℝ}

def surplus (X : Ω → ℝ) (w : Ω) := max (X w) 0

lemma surplus_int (hm : AEMeasurable X Q) :
    Integrable (surplus X) Q ↔ (∫⁻ w, ENNReal.ofReal (X w) ∂Q) ≠ ∞ := by
  have hn : 0 ≤ᵐ[Q] surplus X := ae_of_all _ fun _ => le_max_right _ _
  have hh : AEStronglyMeasurable (surplus X) Q :=
    (hm.max aemeasurable_const).aestronglyMeasurable
  rw [Integrable,and_iff_right hh,hasFiniteIntegral_iff_ofReal hn,lt_top_iff_ne_top]
  simp [surplus]

omit m in
lemma surplus_decomp (X : Ω → ℝ) : X = fun w => surplus X w - surplus (-X) w := by
  funext w
  simp only [surplus,Pi.neg_apply]
  rcases le_total 0 (X w) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

lemma surplus_integral (hi : Integrable X Q) :
    (∫ w, X w ∂Q) = (∫⁻ w, ENNReal.ofReal (X w) ∂Q).toReal -
      (∫⁻ w, ENNReal.ofReal (-X w) ∂Q).toReal := by
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

theorem move_parts (hm : AEMeasurable X Q) (hi : Integrable Y Λ)
    (hp : (∫⁻ w, ENNReal.ofReal (X w) ∂Q) = ∫⁻ z, ENNReal.ofReal (Y z) ∂Λ)
    (hn : (∫⁻ w, ENNReal.ofReal (-X w) ∂Q) = ∫⁻ z, ENNReal.ofReal (-Y z) ∂Λ) :
    Integrable X Q ∧ (∫ w, X w ∂Q) = ∫ z, Y z ∂Λ := by
  have h₁ := (surplus_int hm).mpr (hp.trans_ne ((surplus_int hi.aemeasurable).mp hi.pos_part))
  have h₂ := (surplus_int hm.neg).mpr
    (hn.trans_ne ((surplus_int hi.neg.aemeasurable).mp hi.neg.pos_part))
  have hu : Integrable X Q := (h₁.sub h₂).congr (EventuallyEq.of_eq (surplus_decomp X).symm)
  exact ⟨hu,by rw [surplus_integral hu,surplus_integral hi,hp,hn]⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.surplus_int
#print axioms StableHeat.Growth.Sampling.Quadratic.surplus_decomp
#print axioms StableHeat.Growth.Sampling.Quadratic.surplus_integral
#print axioms StableHeat.Growth.Sampling.Quadratic.move_parts

