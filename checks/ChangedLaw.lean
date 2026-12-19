import checks.ObservedRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Explicit stochastic inputs in the second tilt. They refer to the
likelihood process and the two compensated integrals. The estimates on
the record, on initial tails and on mass exits are not assumptions. -/

def stoppedDensity {Ω : Type*} (X Y : Path Ω) (u u' : Density Ω)
    (a z h : ℝ) (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) (b : (ℝ × ℝ) × Ω) :=
  ENNReal.ofReal (exp (Z b ((record X Y u u' a z h Z b).stop (ell h))))

def changedLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Path Ω) (u u' : Density Ω) (μ η : State) (a z h : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) :=
  (Laplace.jointLaw P X Y μ η a z h).withDensity (stoppedDensity X Y u u' a z h Z)

structure TiltInput {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ m) (X Y : Path Ω) (u u' : Density Ω) (μ η : State) (a z h : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) : Prop where
  regular : ∀ᵐ b ∂Laplace.jointLaw P X Y μ η a z h,
    (record X Y u u' a z h Z b).Regular (ell h)
  past : ∀ A : Set ((ℝ × ℝ) × Ω), NullMeasurableSet A (sample.prod P) →
    (∀ b ∈ Laplace.rect, MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ A}) →
    changedLaw P X Y u u' μ η a z h Z A = Laplace.jointLaw P X Y μ η a z h A
  like : IsometryAt (changedLaw P X Y u u' μ η a z h Z)
    (fun b => (record X Y u u' a z h Z b).mr (ell h))
    (fun b => (record X Y u u' a z h Z b).vr (ell h))
  gap : IsometryAt (changedLaw P X Y u u' μ η a z h Z)
    (fun b => (record X Y u u' a z h Z b).mg (ell h))
    (fun b => (record X Y u u' a z h Z b).vg (ell h))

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


lemma live_ae (q : Share H z) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R) (hw : Wide a h) :
    ∀ᵐ b ∂G₀, Live X Y u u' a z h b := by
  have hu : G₀ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  filter_upwards [Laplace.localize q hz hy hm hw.step,
    hu.ae_le (Measure.quasiMeasurePreserving_snd.ae (path_regular H))] with b hb hr
  exact ⟨hb.1,hr,hb.2⟩

namespace TiltInput
variable (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z)
include J₁
omit [IsProbabilityMeasure P]

lemma probability [IsProbabilityMeasure G₀] : IsProbabilityMeasure H₁ := by
  constructor
  rw [J₁.past univ MeasurableSet.univ.nullMeasurableSet
    (fun _ _ => MeasurableSet.univ),measure_univ]

theorem control (hw : Wide a h) (hL : ∀ᵐ b ∂G₀, Live X Y u u' a z h b) :
    PriceControl G₀ F₁ Mₜ z (√(ell h)) := by
  filter_upwards [J₁.regular,hL] with b hr hl
  intro r h₁ h₂ h₃
  exact ENNReal.ofReal_le_ofReal (hl.cap hw hr h₁ h₂ h₃)

theorem moments (hw : Wide a h) (hL : ∀ᵐ b ∂G₀, Live X Y u u' a z h b)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ)))) :
    LogSample.SecondMoments H₁ S₁ (ell h) (bracketConstant a) := by
  refine ⟨?_,J₁.like,J₁.gap⟩
  have hd : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  exact hd.ae_le ((hL.and J₁.regular).mono fun _ he => he.1.good hw hs hz he.2)

end TiltInput

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.live_ae
#print axioms StableHeat.Growth.Sampling.TiltInput.probability
#print axioms StableHeat.Growth.Sampling.TiltInput.control
#print axioms StableHeat.Growth.Sampling.TiltInput.moments

