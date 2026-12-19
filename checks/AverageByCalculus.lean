import checks.ComparisonScales
import checks.IntegratedBias

/-! Average the calculus estimate using the two series for the heat bands. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a h τ T z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

namespace Tune
variable (q : Tune) (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma J_le_ae_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    ∀ᵐ w ∂zone θ P τ T, 0 ≤ q.Jₛ a h u v w ∧ 0 ≤ q.Sₛ a h u v w ∧
      q.Jₛ a h u v w ≤ 512*q.Sₛ a h u v w + q.bias a h u v w := by
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hu hv
  exact ⟨q.J_nn a hh hu.slice hv.slice w.1,q.S_nn a hh hu.slice hv.slice w.1,
    Manuscript.Details.simplified_calculus q ha hh hu.slice hv.slice w.1⟩

lemma J_int_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Integrable (q.Jₛ a h u v) (zone θ P τ T) := by
  refine (((q.S_int θ hx hy ha hτ hh T).const_mul 512).add
    (q.bias_int θ hx.predictable hy.predictable ha h τ T P)).mono'
      (q.mJₛ a hx.predictable hy.predictable measurable_id' measurable_const).aestronglyMeasurable ?_
  filter_upwards [q.J_le_ae_calculus θ T hx hy ha hτ hh] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact hw.2.2

theorem comp_average_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
    (∫ w, q.Jₛ a h u v w ∂zone θ P τ T) ≤
      512*(∫ w, q.Sₛ a h u v w ∂zone θ P τ T) + C*heatPow a h*q.scale a := by
  obtain ⟨C,hC,hc⟩ := bias_budget_direct θ T hx hy ha hτ
  refine ⟨C,hC,fun t h hh ht => ?_⟩
  have hi := hc t h hh (ht.trans t.dB)
  have hs := (t.S_int θ hx hy ha hτ.le hh T).const_mul 512
  refine (integral_mono_ae (t.J_int_calculus θ T hx hy ha hτ.le hh) (hs.add hi.int)
    ((t.J_le_ae_calculus θ T hx hy ha hτ.le hh).mono fun _ hw => hw.2.2)).trans ?_
  rw [integral_add' hs hi.int,integral_const_mul]
  exact add_le_add le_rfl hi.le

end Tune
end StableHeat.Jump

#print axioms StableHeat.Jump.Tune.J_le_ae_calculus
#print axioms StableHeat.Jump.Tune.J_int_calculus
#print axioms StableHeat.Jump.Tune.comp_average_calculus

