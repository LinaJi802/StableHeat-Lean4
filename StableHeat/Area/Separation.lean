import StableHeat.Area.Events
import StableHeat.Recode.Main

/-! Two sequences of positive cutoffs with a fixed positive probability of separating in time-integrated mass, including on any prescribed noise space. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Joint Cloud Loeb Poisson Counting
universe v

def Gap (a : ℝ) (μ : State) (ξ : ℝ) :=
  ∃ D E : ℕ → ℝ, (∀ n, 0 < D n) ∧ (∀ n, 0 < E n) ∧
    Tendsto D atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) ∧
    ∀ n, ξ < (base a).real (apart a μ (D n) (E n) ξ)

lemma sequences {D E : ℕ → ℝ} (R : Run a μ D) (S : Run a μ E)
    (h : ∀ᶠ n in Loeb.L, ξ < (base a).real (apart a μ (D n) (E n) ξ)) :
    Gap a μ ξ := by
  choose k he hk using fun n =>
    (h.and ((eventually_ge_atTop n).filter_mono Loeb.finer)).exists
  have hm : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  exact ⟨D ∘ k,E ∘ k,fun _ => R.hd _,fun _ => S.hd _,R.vanishes.comp hm,S.vanishes.comp hm,he⟩

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, Gap a μ ξ ∧
      ∃ X Y u v, Solves (toRain (rain a)) μ X u ∧ Solves (toRain (rain a)) μ Y v ∧
        ξ < (Q a).real {w | ξ < |area X w - area Y w|} ∧
        0 < (Q a).real {w | mass (X (7/4) w) ≠ mass (Y (7/4) w)} ∧
        0 < ∫ s in Icc (1:ℝ) 3, (Q a).real {w | X s w ≠ Y s w} := by
  obtain ⟨_,_,R,S,he,hi⟩ := separated_runs ha hl hμ
  obtain ⟨ξ,hξ,h,h'⟩ := persist_both R S he
  exact ⟨ξ,hξ,sequences R S h',_,_,_,_,(Paper.weakSolution_iff ha).mpr R.solution,
    (Paper.weakSolution_iff ha).mpr S.solution,h,he,hi⟩

variable [IsProbabilityMeasure P] (R : Rain a P ℱ)

lemma prob_eq (μ d e ξ) :
    P.real {w | ξ < |area (R.path d μ) w - area (R.path e μ) w|} =
      (base a).real (apart a μ d e ξ) :=
  R.config_law.measureReal_preimage (mapart ..).nullMeasurableSet

/-- The sequences and the separation level can be chosen independently of the noise space. -/
theorem non_cauchy (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, ∃ D E : ℕ → ℝ, (∀ n, 0 < D n) ∧ (∀ n, 0 < E n) ∧
      Tendsto D atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} (R : Rain a P ℱ), ∀ n,
        ξ < P.real {w | ξ < |area (R.path (D n) μ) w - area (R.path (E n) μ) w|} := by
  obtain ⟨ξ,hξ,⟨D,E,hD,hE,hd,he,h⟩,_⟩ := separation ha hl hμ
  refine ⟨ξ,hξ,D,E,hD,hE,hd,he,?_⟩
  intro Ω m P hP ℱ R n
  rw [prob_eq]; exact h n

end StableHeat.Area

