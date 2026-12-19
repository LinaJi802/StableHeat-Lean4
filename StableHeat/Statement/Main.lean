import StableHeat.Statement.Weak
import StableHeat.Statement.Variational
import StableHeat.HalfLine.Witness

/-!
# A direct statement of Theorem 1.2

Only the definitions of the point-source equation, the limiting profile,
the Gaussian variational formula, the adapted Poisson random measure and
the compensated integral enter this version. The critical parameter is
existentially quantified. The probability space for uniqueness is arbitrary.
-/
noncomputable section
namespace StableHeat.Statement
open Set MeasureTheory HalfLine
open scoped NNReal
universe u

/-- Solutions exist for every admissible parameter and every finite
nonnegative starting measure. -/
theorem exists_solution {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : FiniteMeasure ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Rain a P 𝓖) (X : Process Ω) (v : SpaceDensity Ω),
      WeakEquation N μ X v := by
  obtain ⟨X,v,h⟩ := HalfLine.existence ha μ
  exact ⟨_,_,_,inferInstance,_,_,X,v,(weakEquation_iff ha).mpr h⟩

/-- The entire conclusion, with the same noise and filtration in part (ii).
The inequality in part (i) includes the critical parameter. -/
theorem main :
    ContinuousOn eigenvalue (Ioo (1:ℝ) 2) ∧ StrictAntiOn eigenvalue (Ioo (1:ℝ) 2) ∧
    ∃ c ∈ Ioo (1:ℝ) 2, eigenvalue c = 1 ∧
    (∀ a ∈ Ioo (1:ℝ) 2, eigenvalue a = 1 → a = c) ∧
    1.91668358684080516 < c ∧ c < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ c → ∀ μ : FiniteMeasure ℝ,
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓖 : Filtration ℝ≥0 m} (N : Rain a P 𝓖) {X Y v w},
        WeakEquation N μ X v → WeakEquation N μ Y w → ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ∧
    (∀ a : ℝ, c < a → a < 2 → ∀ μ : FiniteMeasure ℝ,
      0 < (∫ _ : ℝ, (1:ℝ) ∂(μ : Measure ℝ)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Rain a P 𝓖)
        (X Y : Process Ω) (v w : SpaceDensity Ω),
        WeakEquation N μ X v ∧ WeakEquation N μ Y w ∧
        0 < ∫ s in Icc (1:ℝ) 3, P.real {ω | X s.toNNReal ω ≠ Y s.toNNReal ω}) ∧
    (∀ a ∈ Ioo (1:ℝ) 2, ∀ {Ω : Type u} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 m} (N : Rain a P 𝓖),
      WeakEquation N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
      ∀ {X v}, WeakEquation N 0 X v → ∀ᵐ ω ∂P, ∀ t, X t ω = 0) := by
  obtain ⟨hc,hd,_,ha,he,hl,hu,h₁,h₂,h₀⟩ := HalfLine.main.{u}
  refine ⟨hc.congr (fun _ h => eigenvalue_eq h),?_,critical,ha,(eigenvalue_eq ha).trans he,
    ?_,hl,hu,?_,?_,?_⟩
  · intro a h b k hab
    rw [eigenvalue_eq h,eigenvalue_eq k]
    exact hd h k hab
  · intro a h e
    exact hd.injOn h ha ((eigenvalue_eq h).symm.trans (e.trans he.symm))
  · intro a h k μ Ω m P hP 𝓖 N X Y v w hx hy
    have h' : a ∈ Ioo (1:ℝ) 2 := ⟨h,k.trans_lt ha.2⟩
    exact h₁ a h k μ N ((weakEquation_iff h').mp hx) ((weakEquation_iff h').mp hy)
  · intro a h k μ hm
    obtain ⟨Ω,m,P,hP,𝓖,N,X,Y,v,w,hx,hy,hg⟩ :=
      h₂ a h k μ (hm.trans_eq (SPDE.eval_one μ))
    have h' : a ∈ Ioo (1:ℝ) 2 := ⟨ha.1.trans h,k⟩
    exact ⟨Ω,m,P,hP,𝓖,N,X,Y,v,w,(weakEquation_iff h').mpr hx,(weakEquation_iff h').mpr hy,hg⟩
  · intro a h Ω m P hP 𝓖 N
    obtain ⟨hz,hs⟩ := h₀ a h N
    exact ⟨(weakEquation_iff h).mpr hz,fun {X v} hx => hs ((weakEquation_iff h).mp hx)⟩

end StableHeat.Statement
