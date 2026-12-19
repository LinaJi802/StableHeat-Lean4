import checks.EnergyAndJensen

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


omit hb hW in
/-- Both displays at the end of step 5 under the second change of measure. -/
theorem under_second_law :
    ∀ᵐ w ∂H₁, ∀ᵐ t ∂volume, t ∈ Ico 0 (T₁ w) →
      DensityResult a (testGap X Y a h w t) (remaining h w t) w.1.2 C δ
        (u (oldTime h w t) w.2) (u' (oldTime h w t) w.2) := by
  filter_upwards [joint_paths q hd hy hm hw hz hs ht] with w hp
  have L := hp.1.live
  have hg := hp.1.path
  obtain ⟨ε,hε,hb'⟩ := L.separated_test («Z» := Z) hw q.positive
  filter_upwards [L.observations hw ht.spatial.positive.le d] with t ho hu
  have hv : t ∈ Icc 0 (spanTime h w.1.1) := ⟨hu.1,hu.2.le.trans hg.horizon.2⟩
  have hw' : t ∈ Ico 0 (S₁ w).E := ⟨hu.1,hu.2.trans_le hg.law.gstops.1.2⟩
  have hD := hε.trans_le (hb' t hv).1
  have hh := (L.small («Z» := Z) hw hs hz hw').trans (by linarith [hw.step.2] : h ≤ 1)
  obtain ⟨S,hS,_,_⟩ := ho hv
  exact ht.spatial.density_result S hw.alpha (L.remaining_pos hw hv) hS hD hh hδ.1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.under_second_law

