import checks.AverageByComparison
import checks.DensityByGap

/-! The bounds in Lemmas 2.5 and 2.6, directly on an arbitrary real-time
solution. They are used inside the proof of Proposition 2.7. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
open Manuscript.Details
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a c τ : ℝ} {N : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {μ : State}

theorem Solution.joint_direct (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : 0 < c) (J : ℝ) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x y, |x-y| ≤ J*√h →
      (∀ η ∈ Ioc (0:ℝ) h, JointBound P X a c C s h b x (fun ω => M η y (X s ω))) ∧
      (DensityPoint P X u s y → JointBound P X a c C s h b x (fun ω => u s ω y)) := by
  obtain ⟨C,hC,he⟩ := joint_positive.{w} ha μ hτ hc J
  refine ⟨C,hC,?_⟩
  intro s hs h hh b hb x y hj
  have hi := he hX s hs h hh b hb x y hj
  exact ⟨hi,fun hd => zero_average hX hd hc hh ((rpow_pos_of_pos hh (γ a)).trans_le hb) hi⟩

theorem Solution.very_small_direct (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x,
      P.real {ω | M h x (X s ω) ∈ Ioc (b/2) b} ≤
        C * (h^ρ a (Lambda a) * (1+log (h^γ a/b))^(Lambda a+1/2)) := by
  obtain ⟨C,hC,h⟩ := window_uniform.{w} ha μ hτ
  exact ⟨C,hC,h hX⟩

theorem Solution.small_density_direct (H : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) :
    ∃ C > 0, ∀ᵐ z ∂spacetime, τ ≤ z.1 → ∀ b > 0,
      P.real {ω | 0 < u z.1 ω z.2 ∧ u z.1 ω z.2 ≤ b} ≤ C*b^(q a (Lambda a)) := by
  obtain ⟨C,hC,B,hB,h⟩ := gap_scale ha hτ
  have hm := SPDE.mass_nn μ
  refine ⟨exp 1 * ((SPDE.mass μ+1)*B),by positivity,?_⟩
  filter_upwards [H.density_point] with z hz hs b hb
  have hl := low_chain H ha hz hb
  have hu := (hl.1.trans_eq hl.2.2.1).trans hl.2.2.2
  have hv := hu.trans (mul_le_mul_of_nonneg_left
    ((h _ hs b hb).1.trans (h _ hs b hb).2) hm)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hv
  refine hv.trans ?_
  rw [mul_assoc _ _ (b^_),mul_assoc _ B]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (exp_pos _).le

end StableHeat.SPDE

#print axioms StableHeat.SPDE.Solution.joint_direct
#print axioms StableHeat.SPDE.Solution.very_small_direct
#print axioms StableHeat.SPDE.Solution.small_density_direct

