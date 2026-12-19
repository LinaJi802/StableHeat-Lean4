import checks.ContactEvent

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

omit q he [IsProbabilityMeasure P] in
lemma finish_range (w : Ω) : τ₀ (b,w) ∈ Icc (0:ℝ) E₀ := by
  have hg : (Sᵇ (b,w)).E ∈ Icc (0:ℝ) E₀ := clock_range hw.step.1 (time_domain hb).1
  exact Icc_subset_Icc_right hg.2 (omega_range (by linarith [hw.lower] : 0 ≤ ell h) hg.1)

omit q he [IsProbabilityMeasure P] in
lemma physical_range (w : Ω) : λ₀ (τ₀ (b,w)) ∈ Icc (0:ℝ) b.1 :=
  (hw.actual hb.1 (finish_range hw hb w)).1

theorem physical_stop : ∃ σ, Cutoff ℱ b.1 σ ∧ σ =ᵐ[Pᵇ] (f₀) := by
  let _ := N.usual
  exact cutoff_version (time_domain hb).1 (ae_of_all _ fun w => physical_range hw hb w)
    (fun _ hr => clock_known q hw hb he (Ioc_subset_Icc_self hr))

omit q he [IsProbabilityMeasure P] in
lemma physical_cap (w : Ω) (hp : (Sᵇ (b,w)).Regular (ell h))
    (hr : r ∈ Icc (0:ℝ) (λ₀ (τ₀ (b,w)))) :
    Zᵇ r w ≤ E₀ / 4 := by
  have hu := (physical_range (N := N) (X := X) (Y := Y) (ξ := ξ) (ξ' := ξ') (z := z) hw hb w).2
  have ht := Icc_subset_Icc_right hu hr
  have hv : uᵣ ∈ Icc 0 (τ₀ (b,w)) := by
    refine ⟨(read_range hw.step.1 ht).1,?_⟩
    apply (age_monotone hw.step.1 (time_domain hb).1).le_iff_le.mp
    rw [read_inverse hw.step.1 ht]
    exact hr.2
  have he : Z₀ (b,w) uᵣ ≤ uᵣ / 4 := (hp.path.rule.cap hv).2
  have hh : Zᵇ r w = Z₀ (b,w) uᵣ := by
    simp only [secondLog,read_inverse hw.step.1 ht]
  rw [hh]
  exact he.trans (div_le_div_of_nonneg_right (read_range hw.step.1 ht).2 (by norm_num))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.finish_range
#print axioms StableHeat.Growth.Sampling.Quadratic.physical_stop
#print axioms StableHeat.Growth.Sampling.Quadratic.physical_cap

