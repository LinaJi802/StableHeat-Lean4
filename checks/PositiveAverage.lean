import checks.EarlyAverage

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

theorem joint_positive (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State) (hτ : 0 < τ)
    (hc : 0 < c) (J : ℝ) :
    ∃ A > 0, ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
      {X : SPDE.Path Ω} {v : SPDE.Density Ω},
      SPDE.Solution N μ X v →
      ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x y, |x-y| ≤ J*√h → ∀ η ∈ Ioc (0:ℝ) h,
      JointBound P X a c A s h b x (fun w => M η y (X s w)) := by
  let C := 4*(c+1)
  have hC : 0 < C := by unfold C;positivity
  let d := (τ/C)^γ a
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨B,_,D,hD,he⟩ := late_joint ha hc (C:=C) le_rfl J hτ
  let A := max (earlyCost μ a τ d) (D*mass μ)
  refine ⟨A,lt_max_of_lt_left (earlyCost_pos μ a hτ hd),?_⟩
  intro Ω m P hP ℱ N X v H s hs h hh b hb x y hj η hη
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  rcases le_total τ (radiusTime a C b) with ht|ht
  · have h₁ := early_bound H ha hτ hd hs (time_floor ha hτ hC hb' ht) hη.1 hh hc x y
    exact ⟨h₁.1,h₁.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rpow_nonneg hb'.le _))⟩
  let f := fun z => b⁻¹ * heatTest η y z
  let g := heatTest (c*h) x
  have hf := (heatTest_data hη.1 y).scale (inv_pos.mpr hb').le
  have hg := heatTest_data (mul_pos hc hh) x
  have hl := average_from_quotient H ha hf hg (hτ.le.trans hs) (B:=D*b^(1+q a (Lambda a)))
    (fun ε hε => by
      have h₂ := he h hh b hb η hη ε hε x y hj f hf (fun _ => le_rfl) s hs (ht.trans hs)
      exact h₂.1.trans h₂.2)
  have hv : D*b^(1+q a (Lambda a))*mass μ ≤ A*b^(1+q a (Lambda a)) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hb'.le _)
  have e (ν : SPDE.State) : eval ν f = M η y ν / b := (test_values ν b η y c h x).1
  change Integrable (fun w => exp (-(M η y (X s w)/b))*eval (X s w) g) P ∧
    (∫ w, exp (-(M η y (X s w)/b))*eval (X s w) g ∂P) ≤ _
  simp_rw [← e]
  exact ⟨hl.1,hl.2.trans hv⟩

end Details

end Manuscript

#print axioms Manuscript.Details.joint_positive

