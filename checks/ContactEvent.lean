import checks.PastCost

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

lemma clock_log_past (hr : r ∈ Icc (0:ℝ) b.1) :
    ∃ F : Ω × ℝ → ℝ, Measurable[(ℱ r).prod inferInstance] F ∧
      ∀ᵐ w ∂Pᵇ, ∀ v ∈ Ico (ell h/2) uᵣ, F (w,v) = Z₀ (b,w) v := by
  obtain ⟨F,hF,hg⟩ := (fiber_model q (time_domain hb) hw.step.1 he).past_log hr (hw.half_in b hb).1
  refine ⟨fun p => F (p.1,age h b.1 p.2),?_,?_⟩
  · let _ := ℱ r
    exact hF.comp (measurable_fst.prodMk ((age_continuous h b.1).measurable.comp measurable_snd))
  filter_upwards [hg] with w hw' v hv
  exact hw' _ (age_domain hw hb hr hv)

lemma clock_known (hr : r ∈ Icc (0:ℝ) b.1) :
    Known Pᵇ ℱ r {w | age h b.1 (τ₀ (b,w)) < r} := by
  have ht := time_domain hb
  have := fiber_prob q ht hw.step.1 he
  have ha : Pᵇ ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨F,hF,hg⟩ := clock_log_past q hw hb he hr
  obtain ⟨D,hD,hd⟩ := past_cost H hw hb hr z
  have hi := Known.touch (U₁ := fun w => (Sᵇ (b,w)).cost) (U₂ := fun w => Z₀ (b,w))
    hD hF (ha.ae_le hd) hg
  have hm := past_mass H ha hr.1 (c₀)
  apply (hm.union hi).congr
  refine ae_of_all _ fun w => ?_
  simp only [mem_union,mem_ofPred_eq,age_lt hw.step.1 hr,finish,LogSample.stop,omega_before,
    record,mass_lt hw.step.1 hr]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.clock_log_past
#print axioms StableHeat.Growth.Sampling.Quadratic.clock_known

