import StableHeat.Recode.Regular

/-! Proposition 3.1, including strong measurability in the supplied data and convergence of the laws on L¹. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud (World base flow noise bins mbins)
variable [IsProbabilityMeasure P]

open SPDE Joint
variable (R : Rain a P ℱ)

def Rain.law (μ : State) (T d : ℝ) : ProbabilityMeasure (Lone T) :=
  densityLaw P T (R.field d μ) (mpanel (R.field_pred d μ))

theorem Rain.law_eq (μ T) : R.law μ T = cutoffLaw a μ T := by
  funext d
  apply Subtype.ext
  have h := R.config_law
  exact (Measure.map_map (pack_meas T (mpanel (Cut.predictable a d μ))) h.measurable).symm.trans
    (congrArg (Measure.map _) h.map_eq)

/-- All cutoff solutions are functions of the given counting measure. All cutoff laws
converge to the L¹ laws of a single weak solution, possibly on another space. -/
theorem regularization (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (∀ d > 0, CutSolution R d μ (R.path d μ) (R.field d μ) ∧
      ∀ ν : State, (μ : Measure ℝ) ≤ ν → ∀ᵐ w ∂P, ∀ t,
        (R.path d μ t w : Measure ℝ) ≤ R.path d ν t w) ∧
    ∃ (X : Path (Room a)) (u : Density (Room a)) (h : Solves (toRain (rain a)) μ X u),
      ∀ T, (∀ᵐ w ∂Q a, Integrable (panel u w) (strip T)) ∧
        Tendsto (R.law μ T) (𝓝[>] 0) (𝓝 (densityLaw (Q a) T u (mpanel h.predictable))) := by
  obtain ⟨_,X,u,h,H⟩ := Joint.existence ha μ
  refine ⟨fun d hd => ⟨R.regular ha hd μ,fun ν hν => R.order ha hd hν⟩,
    X,u,(Paper.weakSolution_iff ha).mpr h,fun T => ?_⟩
  rw [R.law_eq]
  exact H T

end StableHeat.Counting

