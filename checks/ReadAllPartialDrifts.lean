import checks.JointIsometries
import checks.ProjectedCrossings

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

variable (q : Share H z) (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R)
  (hm : second μ η z R) (hw : Wide a h)
  (hz : z ≤ exp (-(nSteps h:ℝ)))
include q hd hy hm hw hz

local notation "bₜ" => Prod.fst b
local notation "bₓ" => Prod.snd b
local notation "c₀" => exp (√(ell h)) * z
local notation "uᵣ" => readTime h bₜ r
local notation "τ₀" => finish X Y ξ ξ' a z h Z₀

local notation "λ₀" => age h bₜ
local notation "E₀" => spanTime h bₜ
local notation "t₀" => halfTime h b
local notation "f₀" => fun w => age h bₜ (τ₀ (b,w))

local notation "F₀" => stoppedDensity X Y ξ ξ' a z h Z₀
local notation "H₀" => changedLaw P X Y ξ ξ' μ η a z h Z₀
local notation "Hᵇ" => Measure.withDensity Pᵇ (fun w => F₀ (b,w))
local notation "Rᵇ" => earlyChange X Y ξ ξ' a 1 h bₜ bₓ

variable (hsc : scale a h ≤ h)
include hsc

local notation "H₂" => secondFibers P N X Y ξ ξ' μ η z h


omit q hd hy hm hw hz hsc [IsProbabilityMeasure P] m in
lemma pull_rate_all {I : Type*} [MeasurableSpace I] {W : I → ℝ → ℝ}
    (hf : Measurable (Function.uncurry W)) (l) :
    Measurable (fun z : I × ℝ => acc l z.2 (W z.1)) := by
  exact measurable_acc (F := fun (p : I × ℝ) v => W p.1 v) (T := fun p => p.2)
    (hf.comp (show Measurable (fun p : (I × ℝ) × ℝ => (p.1.1,p.2)) from
      measurable_fst.fst.prodMk measurable_snd)) measurable_snd l

set_option maxHeartbeats 700000 in
lemma read_partial_acc (F : LogRates → ℝ)
    (hF : ∀ U : Sites Ω × ℝ → LogRates, RateRead U → Measurable (fun r => F (U r))) :
    ∃ D : Sites Ω × ℝ → ℝ, Measurable D ∧ ∀ᵐ p ∂H₀,
      ∀ v ∈ Ico (ell h/2) (τ₀ p), D (p,v) = acc (ell h) v (fun t => F ((Sᵇ p).P t)) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hV := record_read H.ha hx hy' H.high.predictable H.low.predictable h z Z₀
  have hA : H₀ ≪ sample.prod P := (show H₀ ≪ Gᵇ from withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous _ _)
  have hu := pull_rate_all (I := Sites Ω)
    (W := fun p v => F ((record X' Y' ξ ξ' a z h Z₀ p).P v)) (hF _ hV) (ell h)
  refine ⟨_,hu,?_⟩
  filter_upwards [joint_good q hd hy hm hw hz hsc,
    hA.ae_le (Measure.quasiMeasurePreserving_snd.ae (hx'.and hy'')),
    hA.ae_le (Measure.quasiMeasurePreserving_fst.ae rectangle)] with p hg he hb v hv
  rw [acc,acc]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  have hh : r ∈ Icc (0:ℝ) (spanTime h p.1.1) :=
    ⟨(half_pos hg.law.large).le.trans hr.1.le,hr.2.trans (hv.2.le.trans hg.horizon.2)⟩
  exact congrArg F (Sampling.agrees.rates hw hb he hh ξ ξ' z Z₀)

lemma read_partial_gap :
    ∃ D : Sites Ω × ℝ → ℝ, Measurable D ∧ ∀ᵐ p ∂H₀,
      ∀ v ∈ Ico (ell h/2) (τ₀ p), D (p,v) = (Sᵇ p).G v := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hA : H₀ ≪ sample.prod P := (show H₀ ≪ Gᵇ from withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous _ _)
  let U := fun p : Sites Ω × ℝ => age h p.1.1.1 p.2
  have hu : Measurable U := by unfold U age; fun_prop
  have he : Measurable (fun p : Sites Ω × ℝ => p.1.1.2) := by fun_prop
  have ht : Measurable (fun p : Sites Ω × ℝ => p.1.1.1+h) := by fun_prop
  have hs : Measurable (fun p : Sites Ω × ℝ => (p.1.2,U p)) := measurable_fst.snd.prodMk hu
  have h₁ := Laplace.moving H.ha (hx.comp hs) ht he hu
  have h₂ := Laplace.moving H.ha (hy'.comp hs) ht he hu
  have hm' : Measurable (fun p : Sites Ω × ℝ => G X' Y' a z h p.1.1.1 p.1.1.2 (U p) p.1.2) :=
    (h₂.sub h₁).div_const z
  refine ⟨_,hm',?_⟩
  filter_upwards [joint_good q hd hy hm hw hz hsc,
    hA.ae_le (Measure.quasiMeasurePreserving_snd.ae (hx'.and hy'')),
    hA.ae_le (Measure.quasiMeasurePreserving_fst.ae rectangle)] with p hg he' hb v hv
  have hh : v ∈ Icc (0:ℝ) (spanTime h p.1.1) :=
    ⟨(half_pos hg.law.large).le.trans hv.1,hv.2.le.trans hg.horizon.2⟩
  have hs := (hw.actual hb.1 hh).1.1
  simp only [U,G,record,he'.1 _ hs,he'.2 _ hs]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.read_partial_acc
#print axioms StableHeat.Growth.Sampling.Quadratic.read_partial_gap

