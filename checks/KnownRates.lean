import checks.RestrictedTrack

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

def readField (ξ : Density Ω) (h t r : ℝ) (p : Ω × ℝ) := ξ (min (age h t p.2) r) p.1

omit [IsProbabilityMeasure P] in
lemma field_by (hu : Predictable ℱ ξ) (h t r : ℝ) :
    @Measurable ((Ω × ℝ) × ℝ) ℝ (((ℱ r).prod inferInstance).prod inferInstance) _
      (Function.uncurry (readField ξ h t r)) := by
  have hc := cut_meas ℱ r
  unfold Predictable at hu
  let _ := pred ℱ
  let _ := ℱ r
  have hm : @Measurable (Ω × ℝ) (ℝ × Ω) _ _
      (fun p => (min (age h t p.2) r,p.1)) :=
    hc.comp (measurable_fst.prodMk ((age_continuous h t).measurable.comp measurable_snd))
  exact hu.comp ((hm.comp measurable_fst).prodMk measurable_snd)

def priorGap (X' Y' : Ω × ℝ → State) (a h t x : ℝ) (p : Ω × ℝ) :=
  difference (X' (p.1,age h t p.2)) (Y' (p.1,age h t p.2)) (cone a (t+h) x (age h t p.2))

omit [IsProbabilityMeasure P] in
lemma priorGap_meas {X' Y' : Ω × ℝ → State} (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : Measurable X') (hy : Measurable Y') (h t x : ℝ) :
    Measurable (priorGap X' Y' a h t x) := by
  have hs : Measurable (fun p : Ω × ℝ => age h t p.2) :=
    (age_continuous h t).measurable.comp measurable_snd
  have he (U : Ω × ℝ → State) (hu : Measurable U) :
      Measurable (fun p : Ω × ℝ => eval (U (p.1,age h t p.2)) (cone a (t+h) x (age h t p.2))) := by
    simpa only [transform,Real.log_exp,Pi.neg_def,neg_neg,Function.comp_def] using
      (Laplace.moving ha (hu.comp (measurable_fst.prodMk hs))
        (measurable_const (a := t+h)) (measurable_const (a := x)) hs).log.neg
  exact (he X' hx).sub (he Y' hy)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.field_by
#print axioms StableHeat.Growth.Sampling.Quadratic.priorGap_meas

