import checks.HeightEvent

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


local notation "mᵘ" => cutHeight X Y a h
local notation "κ₀" => fun w => cutTime (τ₀ (b,w)) (mᵘ (b,w)) n
local notation "κ₁" => fun w => λ₀ (κ₀ w)

omit q he [IsProbabilityMeasure P] in
lemma height_range (w : Ω) :
    κ₀ w ∈ Icc (0:ℝ) (τ₀ (b,w)) ∧ κ₁ w ∈ Icc (0:ℝ) bₜ := by
  have h := finish_range (N := N) (X := X) (Y := Y) (ξ := ξ) (ξ' := ξ') (z := z) hw hb w
  have hi := cut_range (f := mᵘ (b,w)) h.1 n
  exact ⟨hi,(hw.actual hb.1 (Icc_subset_Icc_right h.2 hi)).1⟩

theorem height_stop (n' : ℕ) :
    ∃ τ, Cutoff ℱ bₜ τ ∧ τ =ᵐ[Pᵇ] fun w =>
      λ₀ (cutTime (τ₀ (b,w)) (mᵘ (b,w)) n') := by
  let _ := N.usual
  refine cutoff_version (time_domain hb).1 ?_
    (fun _ hr => known_height q hw hb he (Ioc_subset_Icc_self hr) n')
  exact ae_of_all _ fun w => (height_range (n := n') hw hb w).2

theorem short_stop (hT : T ∈ Icc (0:ℝ) bₜ) :
    ∃ τ, Cutoff ℱ T τ ∧ τ =ᵐ[Pᵇ] fun w => min T (κ₁ w) := by
  let _ := N.usual
  apply cutoff_version hT.1
  · filter_upwards with w
    exact ⟨le_min hT.1 (height_range (n := n) hw hb w).2.1,min_le_left _ _⟩
  intro r hr
  refine (known_height q hw hb he ⟨hr.1.le,hr.2.trans hT.2⟩ n).congr ?_
  exact ae_of_all _ fun _ => by simp only [mem_ofPred_eq,min_lt_iff,not_lt.mpr hr.2,false_or]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.height_range
#print axioms StableHeat.Growth.Sampling.Quadratic.height_stop
#print axioms StableHeat.Growth.Sampling.Quadratic.short_stop

