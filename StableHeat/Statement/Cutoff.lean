import StableHeat.Statement.Weak
import StableHeat.Recode.Main
import StableHeat.HalfLine.Restriction

/-!
# The mass cutoff in Proposition 3.1

The driving measure and probability space are the ones supplied in
Definition 1.1. Both paths are explicit functions of the initial measure
and the driving measure. No auxiliary random variable is needed.
-/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d : ℝ} {μ η : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}

def cutoffPath (N : Rain a P 𝓖) (μ : State) (d : ℝ) : Process Ω :=
  fun t w => Counting.buildState a d μ (N.N w) t

def cutoffDensity (N : Rain a P 𝓖) (μ : State) (d : ℝ) : SpaceDensity Ω :=
  fun t w => Counting.buildDensity a d μ (N.N w) t

def CutEquation (N : Rain a P 𝓖) (μ : State) (d : ℝ)
    (X : Process Ω) (u : SpaceDensity Ω) : Prop :=
  DensityPath P 𝓖 μ X u ∧
  ∀ φ, Test φ → ∃ I : ℝ≥0 → Ω → ℝ, (∀ᵐ w ∂P, IsCadlag (fun t => I t w)) ∧
    (∀ t, Compensated N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * max (u p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 - d) 0 else 0) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t, eval (X t w) φ = eval μ φ +
      (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), eval (X s.toNNReal w) (deriv (deriv φ))) + I t w

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma cutoff_input (N : Rain a P 𝓖) (μ : State) (d : ℝ) (φ : ℝ → ℝ) (t : ℝ≥0) :
    (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * max (cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 - d) 0
      else 0) = Counting.cutInput a d (N.extend.field d μ) φ 0 t := by
  funext w p
  unfold cutoffDensity Counting.cutInput
  split
  next hp =>
    rw [Real.coe_toNNReal _ hp.1.le]
    rfl
  rfl

theorem cutoff_equation (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : State) :
    CutEquation N μ d (cutoffPath N μ d) (cutoffDensity N μ d) := by
  have h := N.extend.regular ha hd μ
  refine ⟨⟨fun t => ?_,?_,h.initial,fun _ => h.nonneg _,?_,?_⟩,?_⟩
  · have he := h.adapted t t.coe_nonneg
    rwa [extend_apply,Real.toNNReal_coe] at he
  · filter_upwards [h.cadlag] with w hw
    simpa using! cadlag_down hw
  · have he := pred_down h.predictable
    simpa using! he
  · have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h.represents,he] with p hp ht
    unfold cutoffPath cutoffDensity
    rw [Real.coe_toNNReal _ ht.le]
    exact hp
  intro φ hf
  obtain ⟨I,hc,hi,he⟩ := h.weak hf
  refine ⟨fun t => I t,?_,?_,?_⟩
  · filter_upwards [hc] with w hw
    simpa using! cadlag_down hw
  · intro t
    rw [cutoff_input,compensated_iff]
    exact hi _ t.coe_nonneg
  · filter_upwards [he] with w hw t
    change eval (N.extend.path d μ t w) φ = eval μ φ + 1/2 *
      (∫ s in Ioc (0:ℝ) (t:ℝ), eval (N.extend.path d μ s.toNNReal w) (deriv (deriv φ))) + I t w
    rw [restrict_test]
    exact hw t t.coe_nonneg

theorem cutoff_order (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (h : (μ : Measure ℝ) ≤ η) :
    ∀ᵐ w ∂P, ∀ t, (cutoffPath N μ d t w : Measure ℝ) ≤ cutoffPath N η d t w :=
  (N.extend.order ha hd h).mono fun _ hw t => hw t

end StableHeat.Statement
