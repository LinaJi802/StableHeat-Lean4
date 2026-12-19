import StableHeat.HalfLine.Restriction

/-!
# Theorem 1.2 in the half-line formulation of Definition 1.1

The time parameter for solutions and filtrations is ℝ≥0. The time variable
in deterministic Lebesgue integrals is real on the indicated interval.
-/
noncomputable section
namespace StableHeat.HalfLine
open Set MeasureTheory SPDE
open scoped NNReal
universe u

def PathwiseUnique (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} (N : Rain a P ℱ) {X Y : Process Ω} {v w : SpaceDensity Ω},
    Solves N μ X v → Solves N μ Y w → ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω

def Separated (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Rain a P ℱ)
    (X Y : Process Ω) (v w : SpaceDensity Ω), Solves N μ X v ∧ Solves N μ Y w ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {ω | X s.toNNReal ω ≠ Y s.toNNReal ω}

def ZeroUnique (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} (N : Rain a P ℱ),
    Solves N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ {X : Process Ω} {v : SpaceDensity Ω}, Solves N 0 X v → ∀ᵐ ω ∂P, ∀ t, X t ω = 0

lemma pathwise_iff (a μ) : PathwiseUnique.{u} a μ ↔ Counting.PathwiseUnique.{u} a μ := by
  constructor
  · intro h Ω m P hP ℱ R X Y v w hx hy
    filter_upwards [h (down R) (restrict_solution hx) (restrict_solution hy)] with ω hw t ht
    exact hw ⟨t,ht⟩
  intro h Ω m P hP 𝓖 R X Y v w hx hy
  filter_upwards [h R.extend hx.extend hy.extend] with ω hw t
  simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

lemma separated_iff (a μ) : Separated.{u} a μ ↔ Counting.Separated.{u} a μ := by
  constructor
  · rintro ⟨Ω,m,P,hP,𝓖,R,X,Y,v,w,hx,hy,ht⟩
    exact ⟨Ω,m,P,hP,_,R.extend,_,_,_,_,hx.extend,hy.extend,ht⟩
  rintro ⟨Ω,m,P,hP,ℱ,R,X,Y,v,w,hx,hy,ht⟩
  refine ⟨Ω,m,P,hP,_,down R,_,_,_,_,restrict_solution hx,restrict_solution hy,ht.trans_eq ?_⟩
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simp only [Real.coe_toNNReal _ (zero_le_one.trans hs.1)]

theorem existence {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    ∃ X v, Solves (down (Counting.toRain (Joint.rain a))) μ X v := by
  obtain ⟨X,v,h⟩ := Counting.existence ha μ
  exact ⟨_,_,restrict_solution h⟩

theorem main :
    ContinuousOn Lambda (Ioo (1:ℝ) 2) ∧ StrictAntiOn Lambda (Ioo (1:ℝ) 2) ∧
    (∃! a ∈ Ioo (1:ℝ) 2, Lambda a = 1) ∧
    critical ∈ Ioo (1:ℝ) 2 ∧ Lambda critical = 1 ∧
    1.91668358684080516 < critical ∧ critical < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ critical → ∀ μ : State, PathwiseUnique.{u} a μ) ∧
    (∀ a : ℝ, critical < a → a < 2 → ∀ μ : State, 0 < mass μ → Separated.{0} a μ) ∧
    (∀ a ∈ Ioo (1:ℝ) 2, ZeroUnique.{u} a) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := Counting.main.{u}
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_,?_,?_⟩
  · exact fun a h l μ => (pathwise_iff a μ).mpr (h₈ a h l μ)
  · exact fun a h l μ p => (separated_iff a μ).mpr (h₉ a h l μ p)
  · intro a ha Ω m P hP ℱ N
    obtain ⟨hz,h⟩ := h₁₀ a ha N.extend
    refine ⟨solves_iff.mpr hz,fun {X v} hv => ?_⟩
    filter_upwards [h hv.extend] with w hw t
    simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

theorem classification {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (PathwiseUnique.{0} a μ ↔ a ≤ critical ∨ μ = 0) ∧
    (Separated.{0} a μ ↔ critical < a ∧ 0 < mass μ) := by
  rw [pathwise_iff,separated_iff]
  exact Counting.classification ha μ

end StableHeat.HalfLine

