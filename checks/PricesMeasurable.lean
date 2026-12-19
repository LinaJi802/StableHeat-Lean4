import checks.CrossingWeights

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


omit [IsProbabilityMeasure P] in
lemma present_meas (H : Twin N μ η X Y u u') (Hτ : Bounded ℱ τ) (z h) :
    AEMeasurable (present X Y a z h τ) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := version H.high
  obtain ⟨Y',hy,hy'⟩ := version H.low
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hi := Hτ.measurable.mono Hτ.stop.measurableSpace_le le_rfl
  have hj : Measurable (fun b : (ℝ × ℝ) × Ω => τ b.2) := hi.comp measurable_snd
  have hs := (measurable_snd (α := ℝ × ℝ)).prodMk hj
  have hm : Measurable (present X' Y' a z h τ) :=
    ((Laplace.moving H.ha (hy.comp hs) (ht.add measurable_const) he hj).sub
      (Laplace.moving H.ha (hx.comp hs) (ht.add measurable_const) he hj)).div_const z
  refine hm.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with b h₁
  rw [present,present,Laplace.G,Laplace.G,h₁.1 _ (Hτ.mem _).1,h₁.2 _ (Hτ.mem _).1]

omit [IsProbabilityMeasure P] in
lemma bill_meas (H : Twin N μ η X Y u u') (Hτ : Bounded ℱ τ)
    (hA : MeasurableSet[Hτ.stop.measurableSpace] A) (z h) :
    AEMeasurable (bill X Y a z h τ A) (sample.prod P) :=
  (present_meas H Hτ z h).ennreal_ofReal.mul
    (weight_meas (Hτ.measurable.mono Hτ.stop.measurableSpace_le le_rfl)
      (Hτ.stop.measurableSpace_le _ hA) h).aemeasurable

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.present_meas
#print axioms StableHeat.Growth.Sampling.AtExit.bill_meas

