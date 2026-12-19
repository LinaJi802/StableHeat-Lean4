import checks.PositiveBracket

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}


open MeasurableSpace

lemma pred_min (ℱ : Filtration ℝ m) :
    @Measurable ((ℝ × Ω) × ℝ) (ℝ × Ω) ((pred ℱ).prod inferInstance) (pred ℱ)
      (fun q => (min q.2 q.1.1,q.1.2)) := by
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  refine measurable_generateFrom ?_
  rintro _ ⟨s,A,hA,rfl⟩
  rw [show (fun q : (ℝ × Ω) × ℝ => (min q.2 q.1.1,q.1.2)) ⁻¹' (Ioi s ×ˢ A) =
      (Ioi s ×ˢ A) ×ˢ Ioi s by ext; simp only [mem_preimage,mem_prod,mem_Ioi,lt_min_iff]; tauto]
  exact (measurableSet_generateFrom (s := {E | ∃ s A, MeasurableSet[ℱ s] A ∧ E = Ioi s ×ˢ A})
    ⟨s,A,hA,rfl⟩).prod measurableSet_Ioi

lemma pred_integral (hR : Past ℱ R) (s) : Past ℱ (accumulated s R) := by
  let _ : MeasurableSpace (ℝ × Ω) := pred ℱ
  unfold Past at hR ⊢
  have hm : Measurable (fun q : (ℝ × Ω) × ℝ => R (q.1.2,min q.2 q.1.1)) :=
    hR.comp (pred_min ℱ)
  have he := time_integral hm (measurable_const (a := s)) (past_time ℱ)
  convert he using 1
  funext q
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [min_eq_left hr.2]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.pred_min
#print axioms StableHeat.Growth.Dyadic.pred_integral

