import StableHeat.Integrals.Existence
import StableHeat.HalfLine.Solution

/-! Local well-definedness for the specific integrand of (spde), without assuming (spde). -/
noncomputable section
namespace StableHeat.HalfLine
open Real Set MeasureTheory ProbabilityTheory Filter Topology Function Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {φ : ℝ → ℝ} {T : ℝ≥0}

/-- The path and density assumptions in Definition 1.1 before imposing the equation. -/
structure DensityPath (P : Measure Ω) (𝓖 : Filtration ℝ≥0 m) (μ : State)
    (X : Process Ω) (u : SpaceDensity Ω) : Prop where
  adapted : Adapted 𝓖 X
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X t w)
  initial : ∀ᵐ w ∂P, X 0 w = μ
  nonneg : ∀ t w y, 0 ≤ u t w y
  predictable : PredictableDensity 𝓖 u
  represents : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    (X p.2.toNNReal p.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (u p.2.toNNReal p.1 y)

lemma Solves.densityPath (h : Solves R μ X u) : DensityPath P 𝓖 μ X u :=
  ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,h.represents⟩

lemma DensityPath.extend (h : DensityPath P 𝓖 μ X u) :
    Paper.Process P (extendTime 𝓖) μ (fun t => X t.toNNReal) (fun t => u t.toNNReal) :=
  ⟨fun t _ => h.adapted t.toNNReal,h.cadlag.mono (fun _ hw => cadlag_iff.mp hw),
    by simpa using h.initial,fun t => h.nonneg t.toNNReal,predictable_iff.mp h.predictable,
    h.represents⟩

variable [IsProbabilityMeasure P]

theorem DensityPath.integral (h : DensityPath P 𝓖 μ X u) (R : Rain a P 𝓖)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test φ) :
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted 𝓖 I ∧ ∀ T, Compensated R T (input a u φ T) (I T) ∧
      ∀ Y, Compensated R T (input a u φ T) Y → I T =ᵐ[P] Y := by
  have hx (t : ℝ≥0) : ∃ Y : Ω → ℝ, Measurable[𝓖 t] Y ∧ Compensated R t (input a u φ t) Y := by
    have hk : Known (extendTime 𝓖) (input a u φ t) :=
      Paper.field_known 0 t a h.extend.predictable hf.meas
    have hi : FiniteAction P a (input a u φ t) := h.extend.finite ha le_rfl t hf
    obtain ⟨Y,hy,hm,_⟩ := hk.compensated R.extend.toNoise le_rfl t.coe_nonneg
      (hi.finite.mono fun w hw => (smallLarge_int (hi.at_mark w)).mpr hw)
      (fun w p hp => by simp only [input,ite_eq_right hp])
    change Measurable[𝓖 (t:ℝ).toNNReal] Y at hm
    rw [Real.toNNReal_coe] at hm
    exact ⟨Y,hm,compensated_iff.mpr hy⟩
  choose I hi he using hx
  exact ⟨I,hi,fun t => ⟨he t,fun _ => (he t).unique⟩⟩

theorem Compensated.convergence {F : Poisson.Field Ω} {Z : Ω → ℝ}
    (h : Compensated R T F Z) {D : ℕ → Poisson.Field Ω}
    (hd : ∀ n, Schedule a 𝓖 T 0 (D n))
    (hc : TendstoInMeasure P (fun n => discrepancy a (D n) F) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n w =>
      (∫ p, D n w p ∂R.N w) - ∫ p, D n w p ∂intensity a) atTop Z :=
  (compensated_iff.mp h).convergence T.coe_nonneg (fun n => (hd n).plan) hc

end StableHeat.HalfLine
