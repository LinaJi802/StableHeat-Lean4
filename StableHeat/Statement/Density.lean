import StableHeat.Rectangles.AllTimes
import StableHeat.Statement.Small
import StableHeat.Density.Joint
import StableHeat.Density.VerySmall

/-! Heat averages and the estimates of Lemmas 2.5 and 2.6, for a solution
of Definition 1.1. The exceptional sets are independent of the parameters. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

def average (X : Process Ω) (s h x : ℝ) (w : Ω) :=
  ∫ y, kernel h (x-y) ∂(X s.toNNReal w : Measure ℝ)

omit m in
theorem average_eq (s h x : ℝ) : average X s h x = fun w => M h x (X s.toNNReal w) := by
  funext w
  simp only [average,kernel_sub,M,SPDE.eval,heatTest]

theorem density_limit (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ z ∂spacetime, ∀ᵐ w ∂P,
      Tendsto (fun h => ∫ y, kernel h (z.2-y) ∂(X z.1.toNNReal w : Measure ℝ))
        (𝓝[>] 0) (𝓝 (densityOn u w z)) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  filter_upwards [hu.density_point] with z hz
  filter_upwards [hz.2] with w hw
  simp only [kernel_sub]
  exact all_times hw

theorem small_density (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ᵐ z ∂spacetime, τ ≤ z.1 → ∀ b > 0,
      P.real {w | densityOn u w z ∈ Ioc 0 b} ≤ C*b^q a (eigenvalue a) := by
  rw [eigenvalue_eq ha]
  exact (((weakEquation_iff ha).mp S).extend.solution ha).small_density ha hτ

def JointEstimate (P : Measure Ω) (X : Process Ω) (a c C s h b x : ℝ) (Y : Ω → ℝ) :=
  Integrable (fun w => exp (-(Y w/b)) * average X s (c*h) x w) P ∧
    (∫ w, exp (-(Y w/b)) * average X s (c*h) x w ∂P) ≤ C*b^(1+q a (eigenvalue a))

theorem joint (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    {c : ℝ} (hc : 0 < c) (J : ℝ) (hτ : 0 < τ) :
    ∃ C > 0,
    (∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x y, |x-y| ≤ J*√h →
      ∀ η ∈ Ioc (0:ℝ) h, JointEstimate P X a c C s h b x (average X s η y)) ∧
    (∀ᵐ z ∂spacetime, τ ≤ z.1 → ∀ h > 0, ∀ b ≥ h^γ a, ∀ x, |x-z.2| ≤ J*√h →
      JointEstimate P X a c C z.1 h b x (fun w => densityOn u w z)) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  obtain ⟨C,hC,he⟩ := hu.joint ha hc J hτ
  refine ⟨C,hC,?_,?_⟩
  · intro s hs h hh b hb x y hxy η hη
    simp only [JointEstimate,eigenvalue_eq ha,average_eq]
    exact (he s hs h hh b hb x y hxy).1 η hη
  · filter_upwards [hu.density_point] with z hz hs h hh b hb x hxy
    simp only [JointEstimate,eigenvalue_eq ha,average_eq]
    exact (he z.1 hs h hh b hb x z.2 hxy).2 hz

theorem very_small (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x,
      P.real {w | average X s h x w ∈ Ioc (b/2) b} ≤
        C*(h^ρ a (eigenvalue a)*(1+log (h^γ a/b))^(eigenvalue a+1/2)) := by
  simp only [eigenvalue_eq ha,average_eq]
  exact (((weakEquation_iff ha).mp S).extend.solution ha).very_small ha hτ

end StableHeat.Statement
