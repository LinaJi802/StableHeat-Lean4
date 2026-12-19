import checks.StoppedFiber
import checks.StoppedLikelihoodPath
import checks.TimeChangedMartingale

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

/-- A single adapted version agrees at all times, and gives the density
of the second probability on every event observable at the clock time. -/
theorem ratio_martingale (hR : ∀ᵐ w ∂Pᵇ, (Sᵇ (b,w)).Regular (ell h)) :
    ∃ L : Icc (0:ℝ) E₀ → Ω → ℝ,
      Martingale L (clockFiltration ℱ hw.step.1 (time_domain hb).1) Pᵇ ∧
      (∀ᵐ w ∂Pᵇ, ∀ i : Icc (0:ℝ) E₀,
        L i w = LogSample.ratio (ell h) (Sᵇ (b,w)) i.val ∧
        L i w ∈ Ioc 0 (exp (i.val/4))) ∧
      ∀ i : Icc (0:ℝ) E₀, ∀ A, MeasurableSet[ℱ (λ₀ i.val)] A →
        Hᵇ A = ∫⁻ w in A, ENNReal.ofReal (L i w) ∂Pᵇ := by
  let _ := fiber_prob q (time_domain hb) hw.step.1 he
  obtain ⟨σ,hσ,heq,ht⟩ := identify_tilt q hw hb he hR
  have M := fiber_model q (time_domain hb) hw.step.1 he
  have hc : 0 < z * Laplace.start μ η a z h bₜ bₓ := mul_pos q.positive he
  have hi := fiber_start q (time_domain hb) hw.step.1 he
  have hL := M.likelihood hσ hc hi
  refine ⟨_,hL.martingale_clock hw hb.1,?_,?_⟩
  · filter_upwards [M.version hσ hc hi,heq,hR] with w hw' he' hg i
    rw [hw' _ (hw.actual hb.1 i.property).1,rawLike,he',
        ← (age_monotone hw.step.1 (time_domain hb).1).monotone.map_min]
    refine ⟨rfl,exp_pos _,?_⟩
    have hs : min i.val (τ₀ (b,w)) ∈ Icc 0 (τ₀ (b,w)) :=
      ⟨le_min i.property.1 hg.path.gstops.1.1,min_le_right _ _⟩
    exact exp_le_exp.mpr ((hg.path.rule.cap hs).2.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  · intro i A hA
    rw [ht]
    exact (M.history hσ hc hi).past _ (hw.actual hb.1 i.property).1 _ hA

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ratio_martingale

