import checks.SamplingGain

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
local notation "Z" => Quadratic.secondLog N X Y u u' h
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

variable {B K : ℝ}
local notation "T₁" => finish X Y u u' a z h Z
local notation "Y₀" => yValue Y a h d
local notation "L₀" => lValue X Y a h C
local notation "J₀" => jValue X Y u u' a h
local notation "Y₁" => ySpeed X Y u u' a h d
local notation "L₁" => lSpeed X Y u u' a h C
local notation "W₁" => workRate X Y u u' a h d C
local notation "V₁" => costTime X Y u u' a z h d C Z
local notation "B₁" => cutHeight X Y a h
variable {ρ σ M : ℝ}
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "V₂" => days (ell h) L₂
local notation "Y₂" => Windows.paid Q₂ a b L₂ M
local notation "W₂" => Windows.spent Q₂ a ρ b (ell h) L₂ σ M
local notation "P₃" => piSpeed X Y u u' a h C
local notation "C₃" => K + ratioConstant a
local notation "E₃" => Windows.kept Q₂ a b L₂ M
local notation "A₃" => Windows.charged Q₂ a b L₂ M

open Quadratic

variable (q : Share H z)
    (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hb : exp 1 < b) (hW : WeightBounds a δ ρ σ)
include q hd hy hm hw hs hz ht hδ hb hW

theorem explicit_change :
    TiltInput P ℱ X Y u u' μ η a z h Z ∧
    DriftInput H₁ X Y u u' a z h d C Z ∧
    ProductInput H₁ Q₂ a ρ b (ell h) L₂ M ∧
    MomentInput H₁ Q₂ P₃ (ell h) (C₃) L₂ M := by
  have hI := verified_tilt q hd hy hm hw hz hs
  refine ⟨hI, verified_drift q hd hy hm hw hz hs ht, ?_, ?_⟩
  · exact ProductInput.of_centered q hd hy hm hw hs hz ht hI hδ hb hW
      (verified_reward q hd hy hm hw hz hs ht hδ hb hW rfl)
  · exact MomentInput.of_centered q hd hy hm hw hs hz ht hI
      (verified_discount q hd hy hm hw hz hs ht (period_pos hδ.1 (log_gt_one hb).le).le)

theorem verified_moment :
    bracketMean H₁ A₃ (ell h) L₂ ≤ exp (M+C₃*price a b) := by
  obtain ⟨hI,hM,_,hN⟩ := explicit_change (M := M) q hd hy hm hw hs hz ht hδ hb hW
  exact actual_moment q hd hy hm hw hs hz ht hI hM hδ.1 hb hN

theorem verified_finite (hc : Envelope a ε) (hcut : 0 < M)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂Q₀) ≤ L) :
    meanFloor a ρ b L₂ σ M (ell h) (stopError a ε D R L h)
      (averageConstant a R D d c B C K) ≤ bracketMean H₁ Y₂ (ell h) L₂ ∧
      bracketMean H₁ Y₂ (ell h) L₂ ≤ 1 := by
  obtain ⟨hI,hM,hP,_⟩ := explicit_change (M := M) q hd hy hm hw hs hz ht hδ hb hW
  exact PaidValue.bounds hd hc ht hδ.1 hb hW hcut hw hs (.ofPair q hy hm hz hl hI hM hP)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.explicit_change
#print axioms StableHeat.Growth.Sampling.verified_moment
#print axioms StableHeat.Growth.Sampling.verified_finite

