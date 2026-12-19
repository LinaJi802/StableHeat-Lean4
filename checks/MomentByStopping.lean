import checks.JointAccount
import checks.SlicedAccount
import checks.ExplicitChange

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


omit hW in
theorem slices_from_stopping :
    (∀ᵐ t ∂V₂, Budget H₁ (fun w => A₃ w t) (exp (M+C₃*price a b))) ∧
    AEMeasurable (Function.uncurry E₃) ((H₁).prod V₂) := by
  have hI := verified_tilt q hd hy hm hw hz hs
  have hM := verified_drift q hd hy hm hw hz hs ht
  have h₀ := ready q hd hy hm hw hs hz ht hI
  obtain ⟨hi,hk⟩ := event_meas (M := M) H hw ht.guard.le ht.spatial.positive.le
    hδ.1 hb hM.time (h₀.mono fun _ h => h.1)
  exact ⟨moment_over_days q hd hy hm hw hz hs ht (period_pos hδ.1 (log_gt_one hb).le).le
    (large_b hb) hi,hk⟩

omit hW in
theorem moment_by_stopping :
    bracketMean H₁ A₃ (ell h) L₂ ≤ exp (M+C₃*price a b) ∧
    exp (M+C₃*price a b) = b ^ pricePower a M C₃ b ∧
    Tendsto (pricePower a M C₃) atTop (𝓝 0) := by
  have ho := price_little_o hw.alpha hw.power M C₃
  exact ⟨mean_from_slices (by linarith only [hw.lower]) (period_pos hδ.1 (log_gt_one hb).le).le
    (slices_from_stopping (M := M) q hd hy hm hw hs hz ht hδ hb).1,
    ho.2 b (large_b hb),ho.1⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.slices_from_stopping
#print axioms StableHeat.Growth.Sampling.moment_by_stopping

