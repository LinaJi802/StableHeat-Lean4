import checks.DriftChain

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

lemma sq_control (hu : Trace Q ℱ T U U₀)
    (hc : Dominates Q 0 T C (err X Y U L M) (twoSquares X Y))
    (hb : Dominates Q 0 T B (sqEdge U) (twoSquares X Y)) :
    ∃ D, Dominates Q 0 T D (err X Y (mainSquare U) (twice U L) (twice U M))
      (twoSquares X Y) := by
  obtain ⟨A,hA⟩ := hu.bound
  refine ⟨2 * |A| * C + B,?_⟩
  filter_upwards [hA,hc,hb] with w hw h₁ h₂ l r hl hlr hr
  have h₃ := (hw l ⟨hl,hlr.trans hr⟩).trans (le_abs_self A)
  rw [sq_err,add_mul,mul_assoc (2*|A|) C]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h₂ l r hl hlr hr))
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (h₁ l r hl hlr hr)
    (abs_nonneg _) (by positivity)

/-- A bivariate Itô rule derived from the first two conditional increments.
The residual inequalities are required only along the actual paths. -/
theorem chain_rule [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ D J)
    (hy : Process Q N T ρ Y Y₀ E K) (hu : Trace Q ℱ T U U₀) (hj : Changes Q N T U U₀ I)
    (hl : Trace Q ℱ T L L₀) (hm : Trace Q ℱ T M M₀)
    (hc : Dominates Q 0 T C (err X Y U L M) (twoSquares X Y))
    (hb : Dominates Q 0 T B (sqEdge U) (twoSquares X Y)) :
    Process Q N T ρ U U₀ (derived ρ L₀ M₀ I D J E K) I := by
  have h₁ := chain_mean C₀ hx hy hu hj hl hm hc
  obtain ⟨C',hc'⟩ := sq_control hu hc hb
  have h₂ := chain_mean C₀ hx hy hu.square (hj.square hu.past)
    (hu.twice hl) (hu.twice hm) hc'
  rw [sq_derived] at h₂
  refine ⟨hu,hj,h₁,?_,h₂⟩
  have hi := h₂.int.sub ((hu.carry le_rfl le_rfl h₁.int).const_mul 2)
  refine hi.congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,secondBill,add_sub_cancel_left]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sq_control
#print axioms StableHeat.Growth.Sampling.Quadratic.chain_rule

