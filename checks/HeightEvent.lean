import checks.StoppedSpatial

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

omit q hw hb he in
lemma cut_test {M : ℝ → ℝ} :
    cutTime t M n < r ↔ t < r ∨ ∃ s ∈ Ico (0:ℝ) r, (n:ℝ) < M s := by
  change firstMass t (n:ℝ) M < r ↔ _
  rw [exit_iff]
  constructor
  · rintro ⟨s,hs,rfl|⟨hu,h⟩⟩
    · exact Or.inl hs
    exact Or.inr ⟨s,⟨hu,hs⟩,h⟩
  rintro (h|⟨s,hs,h⟩)
  · exact ⟨t,h,Or.inl rfl⟩
  exact ⟨s,hs.2,Or.inr ⟨hs.1,h⟩⟩

omit q he [IsProbabilityMeasure P] in
lemma height_up_to (H : Twin N μ η X Y ξ ξ') (hr : r ∈ Icc (0:ℝ) bₜ) :
    ∃ F : Ω × ℝ → ℝ, Measurable[(ℱ r).prod inferInstance] F ∧
      ∀ᵐ w ∂P, ∀ v ∈ Ico (0:ℝ) uᵣ, F (w,v) = mᵘ (b,w) v := by
  obtain ⟨X',hx,hx'⟩ := past_state H.high hr.1
  obtain ⟨Y',hy,hy'⟩ := past_state H.low hr.1
  let F (p : Ω × ℝ) := max (mass (X' (p.1,λ₀ p.2))) (priorGap X' Y' a h bₜ bₓ p)⁻¹
  refine ⟨F,?_,?_⟩
  · have ha := H.ha
    let _ := ℱ r
    have hi : Measurable (fun p : Ω × ℝ => age h b.1 p.2) :=
      (age_continuous h b.1).measurable.comp measurable_snd
    exact (Cut.mass_meas.comp (hx.comp (measurable_fst.prodMk hi))).max
      (priorGap_meas ha hx hy h bₜ bₓ).inv
  filter_upwards [hx',hy'] with w hh hg v hv
  have h₁ := (time_domain hb).1
  have hm : λ₀ v ∈ Icc (0:ℝ) r :=
    ⟨(span_endpoints hw.step.1 h₁).2.1.symm.trans_le
      ((age_monotone hw.step.1 h₁).monotone hv.1),((age_lt hw.step.1 hr v).mpr hv.2).le⟩
  simp only [F,priorGap,hh _ hm,hg _ hm,cutHeight,oldTime,testGap]

lemma known_height (hr : r ∈ Icc (0:ℝ) bₜ) (n : ℕ) :
    Known Pᵇ ℱ r {w | λ₀ (cutTime (τ₀ (b,w)) (mᵘ (b,w)) n) < r} := by
  have := fiber_prob q (time_domain hb) hw.step.1 he
  have ha : Pᵇ ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨F,hF,hf⟩ := height_up_to hw hb H hr
  have hi := Known.above (M := fun w => mᵘ (b,w)) hF (ha.ae_le hf) n
  apply ((clock_known q hw hb he hr).union hi).congr
  exact ae_of_all _ fun _ => by simp only [mem_union,mem_ofPred_eq,age_lt hw.step.1 hr,cut_test]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cut_test
#print axioms StableHeat.Growth.Sampling.Quadratic.height_up_to
#print axioms StableHeat.Growth.Sampling.Quadratic.known_height

