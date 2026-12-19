import checks.StoppedFiber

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
def stoppedAccount (N : Noise a P ℱ) (X Y : Path Ω) (ξ ξ' : Density Ω) (h : ℝ)
    (U : Sites Ω → ℝ) (p : Sites Ω) :=
  receipts N (corrJump (halfTime h p.1) (earlyB X Y ξ ξ' a h p.1.1 p.1.2)) 0 (U p) p.2

lemma stoppedAccount_meas (H : Twin N μ η X Y ξ ξ') (h) {U : Sites Ω → ℝ} (hU : Measurable U) :
    AEMeasurable (stoppedAccount N X Y ξ ξ' h U) (sample.prod P) := by
  let V : Located Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (corrJump (halfTime h q.1.1)
    (earlyB X Y ξ ξ' a h q.1.1.1 q.1.1.2) (q.1.2,q.2))
  let F : Sites Ω → Mark → ℝ≥0∞ := fun p => (markSpan 0 (U p)).indicator (fun y => V (p,y))
  have hm : Measurable (Function.uncurry F) := by
    have hu : Measurable (fun q : Located Ω => U q.1) := hU.comp measurable_fst
    have ht : Measurable (fun q : Located Ω => q.2.1) := measurable_snd.fst
    have hv : Measurable V := (variable_correction H h).ennreal_ofReal
    exact hv.indicator ((measurableSet_lt (measurable_const (a := (0:ℝ))) ht).inter (measurableSet_le ht hu))
  let R := Counting.toRain N
  have hh := Cloud.mN (R.config_law.measurable.comp (measurable_snd (α := ℝ × ℝ))) hm
  refine hh.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae R.reads] with p hp
  change Cloud.N (R.config p.2) = N.N p.2 at hp
  rw [Function.comp_apply,hp]
  exact lintegral_indicator (markSpan_meas _ _) _


lemma accrual (H : Twin N μ η X Y ξ ξ') {Q : Measure (Sites Ω)}
    (ha : Q ≪ sample.prod P) (h) {U : Sites Ω → ℝ} (hU : AEMeasurable U Q) :
    AEMeasurable (fun p => (stoppedAccount N X Y ξ ξ' h U p).toReal) Q := by
  apply ((stoppedAccount_meas H h hU.measurable_mk).mono_ac ha).ennreal_toReal.congr
  filter_upwards [hU.ae_eq_mk] with p hp
  simp only [stoppedAccount,hp]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.stoppedAccount_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.accrual

