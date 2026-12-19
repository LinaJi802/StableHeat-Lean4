import checks.ClockedDensity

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

abbrev Sites (Ω : Type*) := (ℝ × ℝ) × Ω
abbrev Located (Ω : Type*) := Sites Ω × Mark

omit [IsProbabilityMeasure P] in
lemma variable_boost (H : Twin N μ η X Y ξ ξ') (h) :
    Measurable (fun q : Located Ω => earlyB X Y ξ ξ' a h q.1.1.1 q.1.1.2 (q.1.2,q.2)) := by
  have ht : Measurable (fun q : Located Ω => q.1.1.1 + h) := by fun_prop
  have hx : Measurable (fun q : Located Ω => q.1.1.2) := by fun_prop
  have hs : Measurable (fun q : Located Ω => q.2.1) := by fun_prop
  have hz : Measurable (fun q : Located Ω => q.2.2.2) := by fun_prop
  have hy : Measurable (fun q : Located Ω => q.2.2.1) := by fun_prop
  have hw : Measurable (fun q : Located Ω => (q.2.1,q.1.2)) := by fun_prop
  have hg (U : Path Ω) (hu : Measurable (preState U)) :
      Measurable (fun q : Located Ω =>
        eval (preState U (q.2.1,q.1.2)) (cone a (q.1.1.1+h) q.1.1.2 q.2.1)) := by
    simpa only [transform,Real.log_exp,Pi.neg_def,neg_neg,Function.comp_def] using
      (Laplace.moving H.ha (hu.comp hw) ht hx hs).log.neg
  have hm (u : Density Ω) (hu : Predictable ℱ u) :
      Measurable (fun q : Located Ω => root a (u q.2.1 q.1.2 q.2.2.1)) :=
    (hu.meas.comp (hw.prodMk hy)).pow_const (1/a)
  have hc := (profile_meas H.ha (ht.sub hs) hx hy).mul
    ((hm ξ H.high.predictable).sub (hm ξ' H.low.predictable))
  have hd := (hg X ((predictable_state H.high H.ha).mono (pred_le ℱ) le_rfl)).sub
    (hg Y ((predictable_state H.low H.ha).mono (pred_le ℱ) le_rfl))
  exact ((measurable_const (a := (1:ℝ))).sub (hc.mul hz).neg.exp).div
    (hd.exp.sub_const 1)

omit [IsProbabilityMeasure P] in
lemma variable_correction (H : Twin N μ η X Y ξ ξ') (h) :
    Measurable (fun q : Located Ω => corrJump (halfTime h q.1.1)
      (earlyB X Y ξ ξ' a h q.1.1.1 q.1.1.2) (q.1.2,q.2)) := by
  have ht : Measurable (fun q : Located Ω => halfTime h q.1.1) := by
    unfold halfTime age
    fun_prop
  exact Measurable.ite (measurableSet_lt ht measurable_snd.fst)
    (correction_meas.comp (variable_boost H h)) measurable_const

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.variable_boost
#print axioms StableHeat.Growth.Sampling.Quadratic.variable_correction

