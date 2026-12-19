import StableHeat.Law.Full

/-! Proposition 3.1. Existence, order preservation, and full weak convergence in space-time L¹. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {u : Density Ω}
  {U : Ω → ℝ × ℝ → ℝ}


structure Regularized (a d : ℝ) (μ : State) : Prop where
  adapted : ∀ t, Measurable[flow a t] (Cut.state a d μ t)
  cadlag : ∀ᵐ ω ∂base a, IsCadlag (fun t => Cut.state a d μ (max t 0) ω)
  initial : ∀ᵐ ω ∂base a, Cut.state a d μ 0 ω = μ
  predictable : Predictable (flow a) (Cut.density a d μ)
  represents : Distribution (base a) (Cut.state a d μ) (Cut.density a d μ)
  finite : ∀ T, ∀ᵐ ω ∂base a, Integrable (panel (Cut.density a d μ) ω) (strip T)
  equation : ∀ s ≥ 0, ∀ t ≥ s, ∀ f, Smooth f →
    IsIntegral (noise a) (∀ x, 0 ≤ f x) s t
      (Cut.cutfield a d (Cut.density a d μ) f s t ∘ project a)
      (output (Cut.state a d μ) f s t ∘ project a)
  order : ∀ ν : State, (μ : Measure ℝ) ≤ ν → ∀ᵐ ω ∂base a, ∀ t,
    (Cut.state a d μ t ω : Measure ℝ) ≤ Cut.state a d ν t ω

lemma regularized {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    Regularized a d μ := by
  refine ⟨Cut.adapted _ _ _,(Cut.good ha hd μ).mono (fun _ h =>
    h.cadlag (zero_lt_one.trans ha.1) hd.le),Cut.initial ha hd μ,Cut.predictable _ _ _,
    Cut.represents ha hd μ,fun T => (cut_panel ha hd μ T).int.prod_left_ae,
    fun _ hs _ ht _ => Cut.stochastic_equation ha hd μ hs ht,?_⟩
  intro ν hν
  filter_upwards [Cut.good ha hd μ,Cut.good ha hd ν] with ω h k
  exact Cut.state_order (zero_lt_one.trans ha.1) hd.le hν h k

lemma Run.field_int (R : Run a μ d) (T) :
    ∀ᵐ w ∂Q a, Integrable (panel R.field w) (strip T) :=
  (completion_preserves (dist a)).quasiMeasurePreserving.ae (R.strong T).limit_int

/-- The time marginal at zero is immaterial for L¹. We use (0,T] throughout. -/
theorem existence (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (∀ d > 0, Regularized a d μ) ∧
    ∃ (X : Path (Room a)) (u : Density (Room a)) (h : Solution (rain a) μ X u),
      ∀ T, (∀ᵐ w ∂Q a, Integrable (panel u w) (strip T)) ∧
        Tendsto (cutoffLaw a μ T) (𝓝[>] 0) (𝓝 (densityLaw (Q a) T u (mpanel h.predictable))) := by
  let R := canonicalRun ha μ
  exact ⟨fun _ hd => regularized ha hd μ,_,_,R.solution,fun T => ⟨R.field_int T,R.full T⟩⟩

end StableHeat.Joint

