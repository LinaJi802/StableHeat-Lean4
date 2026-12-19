import checks.JointTally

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

def ratioAt (X Y : Path Ω) (a h : ℝ) (U : ℝ × ℝ → ℝ) (p : Sites Ω) :=
  ratioLog (G X Y a 1 h p.1.1 p.1.2) (currentExp Y (cone a (p.1.1+h) p.1.2)) (U p.1) p.2

omit [IsProbabilityMeasure P] in
lemma ratioAt_meas (H : Twin N μ η X Y ξ ξ') (h) {U : ℝ × ℝ → ℝ} (hU : Measurable U)
    (hn : ∀ b ∈ rect, 0 ≤ U b) :
    AEMeasurable (ratioAt X Y a h U) (sample.prod P) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  have ht : Measurable (fun p : Sites Ω => p.1.1 + h) := by fun_prop
  have he : Measurable (fun p : Sites Ω => p.1.2) := by fun_prop
  have hs : Measurable (fun p : Sites Ω => (p.2,U p.1)) :=
    measurable_snd.prodMk (hU.comp measurable_fst)
  have h₁ := Laplace.moving H.ha (hx.comp hs) ht he (hU.comp measurable_fst)
  have h₂ := Laplace.moving H.ha (hy.comp hs) ht he (hU.comp measurable_fst)
  have hm : Measurable (ratioAt X' Y' a h U) := ((h₂.sub h₁).div_const 1).log.sub h₂.log
  refine hm.aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')] with p hp hw
  simp only [ratioAt,ratioLog,G,currentExp,hw.1 _ (hn _ hp),hw.2 _ (hn _ hp)]

lemma second_measurable (H : Twin N μ η X Y ξ ξ') (hw : Wide a h) (v) :
    AEMeasurable (fun p => Z₀ p v) (sample.prod P) := by
  by_cases hv : v ≤ ell h/2
  · refine (measurable_const (a := (0:ℝ))).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle] with p hp
    exact (second_quiet hw hp p.2 hv).symm
  let U : ℝ × ℝ → ℝ := fun b => age h b.1 v
  have ht : Measurable U := by unfold U age; fun_prop
  have hh : Measurable (halfTime h) := by unfold halfTime age; fun_prop
  have hu (b) (hb : b ∈ rect) : 0 ≤ U b := by
    have h₁ := (time_domain hb).1
    exact (span_endpoints hw.step.1 h₁).2.1.symm.trans_le
      ((age_monotone hw.step.1 h₁).monotone (by linarith [hw.lower] : 0 ≤ v))
  have hg := ratioAt_meas H h ht hu
  have hk := ratioAt_meas H h (ht.min hh) (fun p hp => le_min (hu _ hp) (hw.half_in _ hp).1)
  exact (aemeasurable_const.mul (hg.sub hk)).add (account_meas H h ht).ennreal_toReal

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ratioAt_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.second_measurable

