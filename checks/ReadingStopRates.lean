import checks.AlmostEveryCenter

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

lemma read_acc (F : LogRates → ℝ)
    (hF : ∀ U : Sites Ω × ℝ → LogRates, RateRead U → Measurable (fun r => F (U r))) :
    AEMeasurable (fun p => acc (ell h) (τ₀ p) (fun v => F ((Sᵇ p).P v))) H₀ := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hV := record_read H.ha hx hy' H.high.predictable H.low.predictable h z Z₀
  have hA : H₀ ≪ sample.prod P := (show H₀ ≪ Gᵇ from withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous _ _)
  have ht := read_stop q hd hy hm hw hz hsc
  have hu := measurable_acc (F := fun p v =>
    F ((record X' Y' ξ ξ' a z h Z₀ p).P v)) (hF _ hV) ht.measurable_mk (ell h)
  refine hu.aemeasurable.congr ?_
  filter_upwards [ht.ae_eq_mk,joint_good q hd hy hm hw hz hsc,
    hA.ae_le (Measure.quasiMeasurePreserving_snd.ae (hx'.and hy'')),
    hA.ae_le (Measure.quasiMeasurePreserving_fst.ae rectangle)] with p ht' hg he hb
  rw [← ht',acc,acc]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  have hh : r ∈ Icc (0:ℝ) (spanTime h p.1.1) :=
    ⟨(half_pos hg.law.large).le.trans hr.1.le,hr.2.trans hg.horizon.2⟩
  exact congrArg F (Sampling.agrees.rates hw hb he hh ξ ξ' z Z₀)

omit [IsProbabilityMeasure P] q hd hy hm hz hsc in
include H in
lemma read_G {V : Sites Ω → ℝ} (hv : AEMeasurable V H₀) (hn : ∀ᵐ p ∂H₀, 0 ≤ V p) :
    AEMeasurable (fun p => (Sᵇ p).G (V p)) H₀ := by
  have ha : H₀ ≪ sample.prod P := (show H₀ ≪ Gᵇ from withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous _ _)
  let U (p : Sites Ω) := age h p.1.1 (V p)
  have ht : Measurable (fun p : Sites Ω => p.1.1 + h) := by fun_prop
  have hu : AEMeasurable U H₀ := ht.aemeasurable.sub (ht.aemeasurable.mul hv.neg.exp)
  have h₀ : ∀ᵐ p ∂H₀, 0 ≤ U p := by
    filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_fst.ae rectangle),hn] with p hp hi
    have hr := (time_domain hp).1
    exact ((span_endpoints hw.step.1 hr).2.1.symm.le).trans
      ((age_monotone hw.step.1 hr).monotone hi)
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have he : Measurable (fun p : Sites Ω => p.1.2) := by fun_prop
  have hs := (measurable_snd (α := ℝ × ℝ)).prodMk hu.measurable_mk
  have h₁ := Laplace.moving H.ha (hx.comp hs) ht he hu.measurable_mk
  have h₂ := Laplace.moving H.ha (hy'.comp hs) ht he hu.measurable_mk
  have hm' : Measurable (fun p => G X' Y' a z h p.1.1 p.1.2 (hu.mk U p) p.2) :=
    (h₂.sub h₁).div_const z
  refine hm'.aemeasurable.congr ?_
  filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_snd.ae (hx'.and hy'')),
    hu.ae_eq_mk,h₀] with p hp hk hi
  simp only [G,← hk,hp.1 _ hi,hp.2 _ hi]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.read_acc
#print axioms StableHeat.Growth.Sampling.Quadratic.read_G

