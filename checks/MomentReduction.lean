import checks.RatioPathCap

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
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
theorem MomentInput.of_centered (q : Share H z)
    (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (J₁' : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hc : ∀ᵐ t ∂V₂, ∀ n, Centered H₁ (Windows.localMoment Q₂ P₃ (C₃) L₂ M t n)) :
    MomentInput H₁ Q₂ P₃ (ell h) (C₃) L₂ M := by
  refine ⟨?_,hc⟩
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  have h₁ := live_ae q (tiny_le hz) hy hm hw
  have h₂ := ready q hd hy hm hw hs hz ht J₁'
  filter_upwards [days_in _ _] with t h₀
  filter_upwards [hu.ae_le h₁,hu.ae_le J₁'.regular,h₂,drift_local q hy hm hw hs hz ht J₁',
    hu.ae_le (detected_ae (Z := Z) q hy hm hw hs hz)] with w hw' hp hr hd' hf
  intro _ n
  have hg := hw'.good hw hs ⟨q.positive,hz⟩ hp
  have he := (cut_range (f := B₁ w) hg.horizon.1 n).2
  exact hw'.reduced_regular hw ht hf.1 hg hd'.1 hr.2.2.1
    (s := t-L₂) (t := min t (cutTime (T₁ w) (B₁ w) n))
    (by linarith [h₀.1]) ((min_le_right _ _).trans he)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.MomentInput.of_centered

