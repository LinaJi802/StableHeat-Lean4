import StableHeat.Statement.ReadDensity
import StableHeat.Statement.Marginal
import StableHeat.Statement.Regularization

/-! Uniqueness of the L¹ law and the limit assertion in Proposition 3.1
with an arbitrary solution, even on another probability space. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]
open Joint (strip Lone)
open scoped StableHeat.Joint
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {𝓖' : Filtration ℝ≥0 m'} {N' : Rain a P' 𝓖'}
  {Y : Process Ω'} {v : SpaceDensity Ω'}

theorem density_law (S : WeakEquation N μ X u) (S' : WeakEquation N' μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) :
    P.map (densityL1 u T) = P'.map (densityL1 v T) := by
  obtain ⟨hm,hm',he⟩ := same_law S S' ha
  rw [Measure.map_congr (densityL1_read S.1 T),Measure.map_congr (densityL1_read S'.1 T),
    ← Measure.map_map (readL1_meas T) hm,← Measure.map_map (readL1_meas T) hm',he]

theorem convergence_in_law (N : Rain a P 𝓖) (S : WeakEquation N' μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) :
    TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
      (fun d => densityL1 (cutoffDensity N μ d) T) (𝓝[>] 0)
      (densityL1 v T) (fun _ => P) P' := by
  obtain ⟨X₀,u₀,h₀,H⟩ := (regularization N ha μ).2
  have h := (H T).2
  refine ⟨h.forall_aemeasurable,(densityL1_measurable S.1.predictable T).aemeasurable,?_⟩
  rw! [← density_law h₀ S ha T]
  exact h.tendsto

end StableHeat.Statement
