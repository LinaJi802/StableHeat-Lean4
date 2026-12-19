import checks.BracketBalance
import checks.SquarePrimitive

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}

variable [IsProbabilityMeasure Q]


lemma compensate_martingale (hR : Past ℱ R) (hi : Integrable R (clock Q 0 T))
    (hm : ∀ r ∈ Icc 0 T, Measurable[ℱ r] (D r))
    (hd : ∀ r ∈ Icc 0 T, Integrable (D r) Q)
    (hl : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
      Balance (Q.restrict A) s t D R) :
    Martingale (fun (i : Icc (0:ℝ) T) w => D i.val w - accumulated 0 R (w,i.val))
      (Horizon.during ℱ T) Q := by
  have hu (r) (hr : r ∈ Icc 0 T) :
      Measurable[ℱ r] (fun w => D r w - accumulated 0 R (w,r)) :=
    (hm _ hr).sub (hR.integral 0 r)
  have hb (r) (hr : r ∈ Icc 0 T) :
      Integrable (fun w => accumulated 0 R (w,r)) Q :=
    (hi.mono_measure (clock_sub Q le_rfl hr.2)).integral_prod_left
  have hv (r) (hr : r ∈ Icc 0 T) :
      Integrable (fun w => D r w - accumulated 0 R (w,r)) Q :=
    (hd _ hr).sub (hb _ hr)
  refine ⟨fun i => (hu _ i.property).stronglyMeasurable,?_⟩
  intro i j hij
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i.val) (hv _ j.property)
    (fun _ _ _ => (hv _ i.property).integrableOn) ?_ (hu _ i.property).aestronglyMeasurable).symm
  intro A hA _
  have he := hl _ _ i.property.1 hij j.property.2 A hA
  have hx := he.value
  unfold clock at hx
  rw [integral_prod _ he.int] at hx
  have hy : (∫ w in A, accumulated 0 R (w,j.val) ∂Q) -
      (∫ w in A, accumulated 0 R (w,i.val) ∂Q) =
      (∫ w in A, D j.val w ∂Q) - ∫ w in A, D i.val w ∂Q := by
    rw [← integral_sub (hb _ j.property).integrableOn (hb _ i.property).integrableOn]
    refine (integral_congr_ae ?_).trans hx
    filter_upwards [ae_restrict_of_ae hi.prod_right_ae] with w hw
    exact Sampling.Quadratic.primitive_sub i.property.1 hij j.property.2 hw
  rw [integral_sub (hd _ i.property).integrableOn (hb _ i.property).integrableOn,
    integral_sub (hd _ j.property).integrableOn (hb _ j.property).integrableOn]
  linarith only [hy]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.compensate_martingale

