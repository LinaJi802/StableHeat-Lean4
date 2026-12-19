import checks.KnownRates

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

lemma age_domain (hw : Wide a h) (hb : b ∈ rect) (hr : r ∈ Icc (0:ℝ) b.1)
    (hv : v ∈ Ico (ell h/2) uᵣ) :
    age h b.1 v ∈ Icc (0:ℝ) r := by
  have h := (time_domain hb).1
  exact ⟨(span_endpoints hw.step.1 h).2.1.symm.trans_le
    ((age_monotone hw.step.1 h).monotone (by linarith [hw.lower,hv.1])),
    ((age_lt hw.step.1 hr v).mpr hv.2).le⟩

omit [IsProbabilityMeasure P] in
lemma past_cost (H : Twin N μ η X Y ξ ξ') (hw : Wide a h) (hb : b ∈ rect)
    (hr : r ∈ Icc (0:ℝ) b.1) (z : ℝ) :
    ∃ F : Ω × ℝ → ℝ, Measurable[(ℱ r).prod inferInstance] F ∧
      ∀ᵐ w ∂P, ∀ v ∈ Ico (ell h/2) uᵣ, F (w,v) = (record X Y ξ ξ' a z h Z₀ (b,w)).cost v := by
  obtain ⟨X',hx,hx'⟩ := past_state H.high hr.1
  obtain ⟨Y',hy,hy'⟩ := past_state H.low hr.1
  let F (p : Ω × ℝ) := (rates a (priorGap X' Y' a h b.1 b.2 p)
    (b.1+h-age h b.1 p.2) b.2 (readField ξ h b.1 r p) (readField ξ' h b.1 r p)).cost
  refine ⟨F,?_,?_⟩
  · have hu := field_by H.high.predictable h b.1 r
    have hv := field_by H.low.predictable h b.1 r
    have ha := H.ha
    let _ := ℱ r
    have hd := priorGap_meas ha hx hy h b.1 b.2
    have hm : Measurable (fun p : Ω × ℝ => age h b.1 p.2) := (age_continuous h b.1).measurable.comp (measurable_snd)
    exact (rates_read ha hu hv hd ((measurable_const (a := b.1+h)).sub hm) (measurable_const (a := b.2))).cost
  filter_upwards [hx',hy'] with w hxw hyw v hv
  have ht := age_domain hw hb hr hv
  simp only [F,priorGap,readField,hxw _ ht,hyw _ ht,min_eq_left ht.2,LogSample.cost,record,testGap]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.age_domain
#print axioms StableHeat.Growth.Sampling.Quadratic.past_cost

