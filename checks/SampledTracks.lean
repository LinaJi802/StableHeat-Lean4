import checks.VariableTally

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

variable {Λ : Measure (Sites Ω)} {U : Sites Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma state_at (S : Segment N μ X ξ 1) (ha : Λ ≪ sample.prod P)
    (hu : AEMeasurable U Λ) (hn : ∀ᵐ p ∂Λ, 0 ≤ U p) :
    AEMeasurable (fun p => X (U p) p.2) Λ := by
  obtain ⟨W,hm,he⟩ := Laplace.version S
  refine ((hm.comp (measurable_snd.prodMk hu.measurable_mk)).aemeasurable).congr ?_
  filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_snd.ae he),hu.ae_eq_mk,hn]
    with p hp hh ht
  simpa only [Function.comp_apply,← hh] using hp _ ht

def examined (X Y : Path Ω) (a h : ℝ) (U : Sites Ω → ℝ) (p : Sites Ω) :=
  ratioLog (G X Y a 1 h p.1.1 p.1.2) (currentExp Y (cone a (p.1.1+h) p.1.2)) (U p) p.2

omit [IsProbabilityMeasure P] in
lemma examine (H : Twin N μ η X Y ξ ξ') (ha : Λ ≪ sample.prod P)
    (hu : AEMeasurable U Λ) (hn : ∀ᵐ p ∂Λ, 0 ≤ U p) (h) :
    AEMeasurable (examined X Y a h U) Λ := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  have ht : Measurable (fun p : Sites Ω => p.1.1 + h) := by fun_prop
  have he : Measurable (fun p : Sites Ω => p.1.2) := by fun_prop
  have hs := (measurable_snd (α := ℝ × ℝ)).prodMk hu.measurable_mk
  have h₁ := Laplace.moving H.ha (hx.comp hs) ht he hu.measurable_mk
  have h₂ := Laplace.moving H.ha (hy.comp hs) ht he hu.measurable_mk
  have hm : Measurable (examined X' Y' a h (hu.mk U)) := ((h₂.sub h₁).div_const 1).log.sub h₂.log
  refine hm.aemeasurable.congr ?_
  filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_snd.ae (hx'.and hy')),
    hu.ae_eq_mk,hn] with p hw hp h₀
  simp only [examined,ratioLog,G,currentExp,← hp,hw.1 _ h₀,hw.2 _ h₀]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.state_at
#print axioms StableHeat.Growth.Sampling.Quadratic.examine

