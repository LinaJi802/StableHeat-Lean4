import checks.StoppedReading

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

local notation "bₜ" => Prod.fst b
local notation "bₓ" => Prod.snd b
local notation "c₀" => exp (√(ell h)) * z
local notation "uᵣ" => readTime h bₜ r
local notation "τ₀" => finish X Y ξ ξ' a z h Z₀

local notation "λ₀" => age h bₜ
local notation "E₀" => spanTime h bₜ
local notation "t₀" => halfTime h b
local notation "f₀" => fun w => age h bₜ (τ₀ (b,w))

local notation "F₀" => stoppedDensity X Y ξ ξ' a z h Z₀
local notation "H₀" => changedLaw P X Y ξ ξ' μ η a z h Z₀
local notation "Hᵇ" => Measure.withDensity Pᵇ (fun w => F₀ (b,w))
local notation "Rᵇ" => earlyChange X Y ξ ξ' a 1 h bₜ bₓ

variable (hsc : scale a h ≤ h)
include hsc

def secondFibers (P : Measure Ω) (N : Noise a P ℱ) (X Y : Path Ω) (ξ ξ' : Density Ω)
    (μ η : State) (z h : ℝ) (b : ℝ × ℝ) :=
  (fibers P X Y μ η a z h b).withDensity (fun w =>
    stoppedDensity X Y ξ ξ' a z h (secondLog N X Y ξ ξ' h) (b,w))

lemma second_mixture :
    WeightedLaw H₀ sample (mixing μ η a z h) (secondFibers P N X Y ξ ξ' μ η z h) :=
  (sample_mixture q hd hy hm hw hz).change (density_known q hd hy hm hw hz hsc)

lemma regular_centers :
    ∀ᵐ b ∂sample, ∀ᵐ w ∂fibers P X Y μ η a z h b, (Sᵇ (b,w)).Regular (ell h) :=
  (sample_mixture q hd hy hm hw hz).sections (U := fun p => (Sᵇ p).Regular (ell h))
    (full_regular q hd hy hm hw hz hsc)

lemma normalized_centers :
    ∀ᵐ b ∂sample, IsProbabilityMeasure (secondFibers P N X Y ξ ξ' μ η z h b) := by
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc] with b hb hR
  exact fiber_second_prob q hw hb ((Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hb) hR

lemma preserves_past {A : Set (Sites Ω)} (hA : NullMeasurableSet A (sample.prod P))
    (hp : ∀ b ∈ rect, MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ A}) :
    H₀ A = Gᵇ A := by
  have ha : Gᵇ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hb : H₀ ≪ Gᵇ := withDensity_absolutelyContinuous _ _
  apply (second_mixture q hd hy hm hw hz hsc).equal (sample_mixture q hd hy hm hw hz)
    (hA.mono_ac (hb.trans ha)) (hA.mono_ac ha)
  filter_upwards [rectangle,regular_centers q hd hy hm hw hz hsc] with b hg hR
  exact fiber_preserves q hw hg ((Laplace.uniform q hd (tiny_le hz) hy hm hw.step).2 b hg) hR
    (hp _ hg)

theorem second_joint_prob : IsProbabilityMeasure H₀ := by
  have := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  constructor
  rw [preserves_past q hd hy hm hw hz hsc nullMeasurableSet_univ (fun _ _ => by simp),
    measure_univ]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.second_mixture
#print axioms StableHeat.Growth.Sampling.Quadratic.normalized_centers
#print axioms StableHeat.Growth.Sampling.Quadratic.preserves_past
#print axioms StableHeat.Growth.Sampling.Quadratic.second_joint_prob

