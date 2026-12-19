import StableHeat.Statement.Law
import StableHeat.Area.Density

/-!
# Proposition 3.1 on nonnegative time

Convergence in distribution is mathlib's `TendstoInDistribution` with
values in the Borel space of L¹. The same weak solution is used for all
terminal times.
-/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d : ℝ} {μ η : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}

open Joint (Room Q strip Lone pack panel)
open scoped StableHeat.Joint
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma cutoffL1 (N : Rain a P 𝓖) (μ : State) (T d : ℝ) :
    densityL1 (cutoffDensity N μ d) T = Area.field N.extend μ T d :=
  densityL1_restrict (N.extend.field d μ) T

theorem regularization (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (∀ d > 0, CutEquation N μ d (cutoffPath N μ d) (cutoffDensity N μ d) ∧
      (∀ η : State, (μ : Measure ℝ) ≤ η → ∀ᵐ w ∂P, ∀ t,
        (cutoffPath N μ d t w : Measure ℝ) ≤ cutoffPath N η d t w) ∧
      ∀ T, ∀ᵐ w ∂P, ⇑(densityL1 (cutoffDensity N μ d) T w) =ᵐ[strip T]
        densityOn (cutoffDensity N μ d) w) ∧
    ∃ (X : Process (Room a)) (u : SpaceDensity (Room a)),
      WeakEquation (down (Counting.toRain (Joint.rain a))) μ X u ∧
      ∀ T : ℝ, (∀ᵐ w ∂Q a, ⇑(densityL1 u T w) =ᵐ[strip T] densityOn u w) ∧
        TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
          (fun d => densityL1 (cutoffDensity N μ d) T)
          (𝓝[>] 0) (densityL1 u T) (fun _ => P) (Q a) := by
  obtain ⟨_,X,u,h,hl⟩ := Counting.regularization N.extend ha μ
  have hw := (weakEquation_iff ha).mpr (restrict_solution h)
  refine ⟨fun d hd => ?_,_,_,hw,fun T => ⟨(representsL1 hw.1 T).mono fun _ he => he.2,?_⟩⟩
  · have hh := cutoff_equation N ha hd μ
    exact ⟨hh,fun _ hη => cutoff_order N ha hd hη,fun T =>
      (representsL1 hh.1 T).mono fun _ he => he.2⟩
  simp only [cutoffL1,densityL1_restrict]
  exact ⟨fun d => (Area.field_meas N.extend μ T d).aemeasurable,
    (Joint.pack_meas T (Joint.mpanel h.predictable)).aemeasurable,(hl T).2⟩

/-- In the supercritical regime the very same L¹ fields fail the
Cauchy criterion in probability, on every supplied noise space. -/
theorem non_cauchy (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a)
    (hm : 0 < mass μ) {T : ℝ} (ht : 3 ≤ T) :
    ¬ Area.CauchyInProbability P (fun d => densityL1 (cutoffDensity N μ d) T) ∧
    ∀ g : Ω → Lone T, ¬ TendstoInMeasure P
      (fun d => densityL1 (cutoffDensity N μ d) T) (𝓝[>] 0) g := by
  have hl := (critical_regimes ha).2.mpr hc
  have hn : μ ≠ 0 := fun he => hm.ne' ((mass_zero _).mpr he)
  simp only [cutoffL1]
  exact ⟨Area.density_not_cauchy N.extend ha hl hn ht,Area.density_no_limit N.extend ha hl hn ht⟩

end StableHeat.Statement

