import checks.PricesMeasurable

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


namespace AtExit
open Laplace
variable {τ : Ω → ℝ} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "R₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z


lemma section_eq (q : Share H z) (Hτ : Bounded ℱ τ)
    (hA : MeasurableSet[Hτ.stop.measurableSpace] A) (hh : 0 < h) (hc : 0 < c)
    (b : ℝ × ℝ) (hb : b ∈ rect) :
    (∫⁻ w, ENNReal.ofReal (Laplace.terminal X Y a z h (b,w) / c) * weight h τ A (b,w) ∂P) =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ w, bill X Y a z h τ A (b,w) ∂P := by
  have ht : b.1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1.1],hb.1.2⟩
  have J := gap_endpoint H ht hh z b.2
  have hn : ∀ᵐ w ∂P, 0 ≤ stopG X Y a z h b.1 b.2 1 w ∧
      0 ≤ stopG X Y a z h b.1 b.2 (τ w) w := by
    filter_upwards [Laplace.bounds q ht.2 hh b.2] with w hw
    rw [stopG,min_eq_right ht.2,stopG]
    exact ⟨(hw _ ⟨ht.1,le_rfl⟩).1,
      (hw _ ⟨le_min (Hτ.mem w).1 ht.1,min_le_right ..⟩).1⟩
  have hm := weight_at Hτ hA h b
  have he := J.transfer Hτ hc hn hm
  rw [lintegral_withDensity_eq_lintegral_mul₀ (J.int.div_const c).aemeasurable.ennreal_ofReal
    (hm.mono Hτ.stop.measurableSpace_le le_rfl).aemeasurable] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr
    intro w
    simp only [Pi.mul_apply,stopG,min_eq_right ht.2,Laplace.terminal]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')]
  refine lintegral_congr fun w => ?_
  rw [bill,present,ENNReal.ofReal_div_of_pos hc,ENNReal.div_eq_inv_mul,mul_assoc]
  by_cases hs : τ w ≤ b.1
  · rw [stopG,min_eq_left hs]
  have hu : (b,w) ∉ test τ A := fun h => hs h.2
  simp [weight,hu]

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.section_eq

