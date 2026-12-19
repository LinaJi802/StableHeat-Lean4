import checks.DeficitFixedTests

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

/-- Recover the positive-time identities and the zero limit from the
stationary test formula for the differentiated score and the two L¹ limits of the Jensen integrands. -/
theorem increments_by_fixed_tests (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) :
    Balance.Increment (deficit q τ T P X Y u v) (deltaF q τ T P X Y) (flux q τ T P a u v) := by
  have hr := flux_down_to_zero q hx hy ha hτ T
  have hi : IntegrableOn (deltaF q τ T P X Y) (Ioc 0 1) :=
    (score_int q T hx hy (hτ.trans ht)).sub (score_int q T hx hy hτ)
  have hj (x) (hx : x ∈ Ioc (0:ℝ) 1) : IntegrableOn (flux q τ T P a u v) (Ioc x 1) :=
    hr.mono_set (Ioc_subset_Ioc_left hx.1.le)
  refine ⟨?_,deficit_L1 q hx hy hτ T,hi,fun h hh => integral_nonneg fun _ => priced_nn q P a T hx.nonneg hy.nonneg _ hh,
    hj,?_⟩
  · intro h hh
    obtain ⟨_,_,h₁,h₂,h₃⟩ := jensen_formula q hx hy hτ hh T
    exact h₃.trans_eq (h₁.trans h₂).symm
  intro x y h₁ h₂ h₃
  exact heat_increment h₁ h₂ h₃ (deficit_on_closed q hx hy hτ h₁ T) hi
    (hj x ⟨h₁,h₂.trans h₃⟩) (fun _ => derivative_from_fixed_tests q hx hy ha hτ ht)

theorem identity_by_fixed_tests (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) :
    Tendsto (deficit q τ T P X Y u v) (𝓝[>] 0) (𝓝 0) ∧
    (∀ h ∈ Ioc (0:ℝ) 1, 0 ≤ deficit q τ T P X Y u v h) ∧
    IntegrableOn (flux q τ T P a u v) (Ioc 0 1) ∧
    ∀ h ∈ Ioo (0:ℝ) 1,
      HasDerivAt (deficit q τ T P X Y u v) (flux q τ T P a u v h - deltaF q τ T P X Y h) h ∧
      score q T P X Y T h - score q T P X Y τ h =
        -deriv (deficit q τ T P X Y u v) h + flux q τ T P a u v h := by
  have b := increments_by_fixed_tests q hx hy ha hτ ht
  refine ⟨b.limit,b.pos,flux_down_to_zero q hx hy ha hτ T,fun _ hh => ?_⟩
  have hd := derivative_from_fixed_tests q hx hy ha hτ ht hh
  refine ⟨hd,?_⟩
  rw [hd.deriv,deltaF]
  ring

end StableHeat.Physical

#print axioms StableHeat.Physical.increments_by_fixed_tests
#print axioms StableHeat.Physical.identity_by_fixed_tests

