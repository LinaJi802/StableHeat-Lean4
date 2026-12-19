import checks.ExactExitClock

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


def test (τ : Ω → ℝ) (A : Set Ω) : Set ((ℝ × ℝ) × Ω) :=
  {q | q.2 ∈ A ∧ τ q.2 ≤ q.1.1}

def weight (h : ℝ) (τ : Ω → ℝ) (A : Set Ω) (q : (ℝ × ℝ) × Ω) :=
  (test τ A).indicator (fun b => ENNReal.ofReal (exitWeight h (τ b.2) b.1.1)) q

def present (X Y : Path Ω) (a z h : ℝ) (τ : Ω → ℝ) (q : (ℝ × ℝ) × Ω) :=
  Laplace.G X Y a z h q.1.1 q.1.2 (τ q.2) q.2

def bill (X Y : Path Ω) (a z h : ℝ) (τ : Ω → ℝ) (A : Set Ω) (q : (ℝ × ℝ) × Ω) :=
  ENNReal.ofReal (present X Y a z h τ q) * weight h τ A q

lemma test_meas (hm : Measurable τ) (hA : MeasurableSet A) :
    MeasurableSet (test τ A) :=
  (hA.preimage measurable_snd).inter
    (measurableSet_le (hm.comp measurable_snd) (measurable_fst.comp measurable_fst))

lemma weight_meas (hm : Measurable τ) (hA : MeasurableSet A) (h) :
    Measurable (weight h τ A) := by
  refine Measurable.indicator ?_ (test_meas hm hA)
  unfold exitWeight
  fun_prop

lemma weight_at (Hτ : Bounded ℱ τ) (hA : MeasurableSet[Hτ.stop.measurableSpace] A)
    (h) (b : ℝ × ℝ) :
    Measurable[Hτ.stop.measurableSpace] (fun w => weight h τ A (b,w)) := by
  change Measurable[Hτ.stop.measurableSpace]
    ((A ∩ {w | τ w ≤ b.1}).indicator (fun w => ENNReal.ofReal (exitWeight h (τ w) b.1)))
  refine Measurable.indicator ?_ (hA.inter (measurableSet_le Hτ.measurable measurable_const))
  exact ((measurable_const.sub Hτ.measurable).pow_const _).ennreal_ofReal

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.test_meas
#print axioms StableHeat.Growth.Sampling.AtExit.weight_meas
#print axioms StableHeat.Growth.Sampling.AtExit.weight_at

