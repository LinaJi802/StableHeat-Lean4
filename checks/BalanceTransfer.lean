import checks.BoxBalance

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}

/-- A direct compensator-change theorem. The jump factor is tested
at all points of the counting measure. The predictable version of the
likelihood only has to agree with it at intensity-almost every point. -/
theorem Balance.transfer [IsFiniteMeasure Q] (C₀ : Balance N Q t ρ)
    (Lw : PastLaw Q Q' ℱ t Z) (hW : MarkTest ℱ W) (hb : MarkTest ℱ β)
    (hp : ∀ᵐ w ∂Q, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 t → Z p.1 w = W (w,p))
    (hj : ∀ᵐ w ∂Q, ∀ᵐ p ∂N.N w, p.1 ∈ Ioc 0 t → Z p.1 w = W (w,p) * β (w,p)) :
    Balance N Q' t (β * ρ) := by
  refine ⟨Lw.time,Lw.ac.trans C₀.ac,hb.mul C₀.meas,
    fun _ hd => C₀.transfer_finite Lw hd,fun D hd K hK => ?_⟩
  have hv : (∫⁻ _ : Ω, intensity a D ∂Q) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hd.finite.ne (measure_ne_top _ _)
  rw [← (box_transfer (count_reader N) Lw C₀.ac hd (C₀.finite D hd) hK).2,
    ← (box_transfer (intensity_reader N) Lw C₀.ac hd hv
      (K := β * ρ * K) ((hb.mul C₀.meas).mul hK)).2]
  have h₁ : (∫⁻ w, tally N.N D (jumpWeight Z K) w ∂Q) =
      ∫⁻ w, tally N.N D (W * β * K) w ∂Q := by
    apply tally_congr hd
    filter_upwards [hj] with w hw
    filter_upwards [hw] with p he hs
    rw [jumpWeight,he hs]
    rfl
  rw [h₁,C₀.swap D hd (W * β * K) ((hW.mul hb).mul hK)]
  apply tally_congr hd
  filter_upwards [hp] with w hw
  filter_upwards [hw] with p he hs
  simp only [jumpWeight,he hs,Pi.mul_apply]
  ac_rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Balance.transfer

