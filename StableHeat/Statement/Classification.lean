import StableHeat.Statement.Main

/-! Direct forms of Propositions 2.7, 2.14, 4.4 and their consequences.
The critical inequality is weak on the uniqueness side. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem certificate :
    1 < eigenvalue 1.91668358684080516 ∧ eigenvalue 1.91668358684080517 < 1 ∧
    (1.91668358684080517:ℝ) - 1.91668358684080516 = 1/10^17 := by
  have hl : (1.91668358684080516:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  have hu : (1.91668358684080517:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  rw [eigenvalue_eq hl,eigenvalue_eq hu,
    show (1.91668358684080516:ℝ) = lower by norm_num [lower],
    show (1.91668358684080517:ℝ) = upper by norm_num [upper]]
  exact ⟨StableHeat.certificate.1,StableHeat.certificate.2,endpoints.2.2.2⟩

theorem uniqueness {Y : Process Ω} {v : SpaceDensity Ω}
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ eigenvalue a)
    (S : WeakEquation N μ X u) (S' : WeakEquation N μ Y v) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  rw [eigenvalue_eq ha] at hl
  have H := ((weakEquation_iff ha).mp S).extend.solution ha
  have H' := ((weakEquation_iff ha).mp S').extend.solution ha
  filter_upwards [pathwise_unique ha hl μ N.extend.toNoise H H'] with w hw t
  simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : eigenvalue a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Rain a P 𝓖)
      (X Y : Process Ω) (u v : SpaceDensity Ω),
      WeakEquation N μ X u ∧ WeakEquation N μ Y v ∧
      P.map (fun w t => X t w) = P.map (fun w t => Y t w) ∧
      0 < (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      (∫ w, duration X Y w ∂P) =
        (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      0 < P.real {w | 0 < duration X Y w} ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |integrated X w - integrated Y w|} := by
  rw [eigenvalue_eq ha] at hl
  obtain ⟨X,Y,u,v,hx,hy,he,_,⟨ξ,hξ,h⟩,ht,hi,hg⟩ := HalfLine.separation ha hl hμ
  refine ⟨_,_,_,inferInstance,_,_,X,Y,u,v,(weakEquation_iff ha).mpr hx,
    (weakEquation_iff ha).mpr hy,he,hi,ht,hg,ξ,hξ,h.le.trans ?_⟩
  exact measureReal_mono (fun w h' => (show ξ < |integrated X w - integrated Y w| from h').le)

/-- The two logical directions use the same definition of solution. -/
theorem classification (ha : a ∈ Ioo (1:ℝ) 2) (μ : FiniteMeasure ℝ) :
    ((∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓖 : Filtration ℝ≥0 m} (N : Rain a P 𝓖) {X Y v w},
      WeakEquation N μ X v → WeakEquation N μ Y w → ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω)
       ↔ 1 ≤ eigenvalue a ∨ μ = 0) ∧
    ((∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Rain a P 𝓖)
        (X Y : Process Ω) (v w : SpaceDensity Ω),
        WeakEquation N μ X v ∧ WeakEquation N μ Y w ∧
        0 < ∫ s in Icc (1:ℝ) 3, P.real {ω | X s.toNNReal ω ≠ Y s.toNNReal ω})
       ↔ eigenvalue a < 1 ∧ μ ≠ 0) := by
  have h : μ ≠ 0 ↔ 0 < mass μ := by
    exact ⟨fun hn => lt_of_le_of_ne (mass_nn μ) (fun h => hn ((mass_zero μ).mp h.symm)),
      fun hp h => hp.ne' ((mass_zero μ).mpr h)⟩
  simp only [weakEquation_iff ha,eigenvalue_eq ha,(critical_regimes ha).1,
    (critical_regimes ha).2,h]
  have H := HalfLine.classification ha μ
  refine ⟨Iff.trans ?_ H.1,H.2⟩
  constructor
  · intro h Ω m P hP 𝓖 N X Y v w hx hy
    exact h N ((weakEquation_iff ha).mpr hx) ((weakEquation_iff ha).mpr hy)
  · intro h Ω m P hP 𝓖 N X Y v w hx hy
    exact h N ((weakEquation_iff ha).mp hx) ((weakEquation_iff ha).mp hy)

end StableHeat.Statement
