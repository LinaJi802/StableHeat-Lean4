import checks.DensityInteraction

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


variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma dValue_int : Integrable (dValue a φ f g) := by
  have hv := S.high.meas
  have hu := S.low.meas
  have hw := hφ.meas
  have hm : Measurable (dValue a φ f g) := by unfold dValue powerRate root; fun_prop
  refine (S.high.int.const_mul ((1+C)^a)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [S.order] with y hy
  have ht := powerSlope_limit ha (f y) (g y) (φ y)
  apply le_of_tendsto ht.norm
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with k hk
  have h := powerSlope_bound ha hk (S.low.nn _) hy (show φ y ∈ Icc 0 C from ⟨hφ.nn _,hb _⟩)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

lemma interaction_int : Integrable (interaction a φ f g) := by
  have hi := dValue_int S ha hφ hb
  have hj := dValue_int (sameSlice S.low) ha hφ hb
  refine ((hi.sub hj).div_const a).congr ?_
  filter_upwards with x
  rw [Pi.sub_apply,← interaction_eq ha (hφ.nn _) (S.low.nn _),mul_div_cancel_left₀ _
    (zero_lt_one.trans ha).ne']

lemma interaction_budget :
    a * (∫ x, interaction a φ f g x) ∈ Icc (0:ℝ) (C^(a-1)*(total f-total g)) := by
  have hi := (interaction_int S ha hφ hb).const_mul a
  have he : ∀ᵐ y, a * interaction a φ f g y ∈ Icc (0:ℝ) (C^(a-1)*(f y - g y)) :=
    S.order.mono fun y hy => interaction_bound ha ⟨hφ.nn _,hb _⟩ (S.low.nn y) hy
  rw [← integral_const_mul]
  refine ⟨integral_nonneg_of_ae (he.mono fun _ h => h.1),?_⟩
  have hn := (S.high.int.sub' S.low.int).const_mul (C^(a-1))
  exact (integral_mono_ae hi hn (he.mono fun _ h => h.2)).trans_eq (by
    rw [integral_const_mul,integral_sub S.high.int S.low.int]
    rfl)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.dValue_int
#print axioms StableHeat.Growth.Dyadic.interaction_int
#print axioms StableHeat.Growth.Dyadic.interaction_budget

