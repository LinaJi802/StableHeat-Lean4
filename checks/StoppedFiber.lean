import checks.PhysicalCutoff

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

local notation "bₜ" => Prod.fst b
local notation "bₓ" => Prod.snd b
local notation "c₀" => exp (√(ell h)) * z
local notation "uᵣ" => readTime h bₜ r
local notation "τ₀" => finish X Y ξ ξ' a z h Z₀

variable (q : Share H z) (hw : Wide a h) (hb : b ∈ rect) (he : 0 < initial μ η a z h b)
include q hw hb he

local notation "λ₀" => age h bₜ
local notation "E₀" => spanTime h bₜ
local notation "t₀" => halfTime h b
local notation "f₀" => fun w => age h bₜ (τ₀ (b,w))

local notation "F₀" => stoppedDensity X Y ξ ξ' a z h Z₀
local notation "H₀" => changedLaw P X Y ξ ξ' μ η a z h Z₀
local notation "Hᵇ" => Measure.withDensity Pᵇ (fun w => F₀ (b,w))
local notation "Rᵇ" => earlyChange X Y ξ ξ' a 1 h bₜ bₓ

theorem identify_tilt (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h)) :
    ∃ σ, Ceiling Pᵇ N b.1 t₀ σ Xᵇ Yᵇ Eᵇ (E₀/4) ∧ σ =ᵐ[Pᵇ] (f₀) ∧
      Hᵇ = localTilt Pᵇ N b.1 t₀ σ Xᵇ Yᵇ Eᵇ := by
  obtain ⟨σ,hσ,heq⟩ := physical_stop q hw hb he
  refine ⟨σ,⟨hσ,hw.half_in b hb,?_⟩,heq,?_⟩
  · filter_upwards [hR,heq] with w hw' hg r hr
    rw [hg] at hr
    exact physical_cap hw hb w hw' hr
  · apply withDensity_congr_ae
    filter_upwards [heq] with w hg
    rw [high,rawLike,min_eq_right (hσ.range w).2,hg]
    rfl

lemma fiber_preserves (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h))
    (hA : MeasurableSet[ℱ t₀] A) : Hᵇ A = Pᵇ A := by
  obtain ⟨σ,hσ,_,ht⟩ := identify_tilt q hw hb he hR
  rw [ht]
  exact second_past q (time_domain hb) hw.step.1 he hσ ⟨(hw.half_in b hb).1,le_rfl⟩ hA

theorem fiber_second_prob (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h)) :
    IsProbabilityMeasure Hᵇ := by
  obtain ⟨σ,hσ,_,ht⟩ := identify_tilt q hw hb he hR
  rw [ht]
  exact second_probability q (time_domain hb) hw.step.1 he hσ

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.identify_tilt
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_preserves
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_second_prob

