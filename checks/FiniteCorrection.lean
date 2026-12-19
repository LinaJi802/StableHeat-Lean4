import checks.GapModel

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

def after (s : ℝ) (J : Fee Ω) (q : Ω × Mark) := if s < q.2.1 then J q else 0

def corrJump (s : ℝ) (E : Fee Ω) := after s (fun q => correction (E q))

lemma after_mark (hj : MarkReal ℱ J) (s : ℝ) : MarkReal ℱ (after s J) := by
  let _ := pred ℱ
  have ht : MeasurableSet {p : Entry Ω | s < p.1.1} :=
    ((past_time ℱ).comp measurable_fst) measurableSet_Ioi
  exact Measurable.ite ht hj measurable_const

lemma corr_mark (he : MarkReal ℱ E) (s) : MarkReal ℱ (corrJump s E) :=
  after_mark (he.unary correction_meas) s

omit m in
lemma corr_nonneg (s) (E : Fee Ω) (q) : 0 ≤ corrJump s E q := by
  unfold corrJump after
  split
  · exact correction_nn _
  exact le_rfl

include M in
lemma GapModel.correction_finite [IsProbabilityMeasure P] (s : ℝ) :
    ∀ᵐ w ∂Q, FiniteTotal N (corrJump s E) T w := by
  filter_upwards [M.both,M.change,M.low.points.jumps,M.balance.ac.ae_le N.simple_marks,
    M.gap.jump_energy M.balance M.finite,M.low.jump_energy M.balance M.finite]
    with w hw hh hk h₀ h₁ h₂
  obtain ⟨δ,hd,hb,hc⟩ := hw
  apply FiniteTotal.compare h₀ (corr_mark M.mark s) (corr_nonneg _ _) h₁ h₂
    (B := 2 / (δ*δ)^2)
  intro p hp hn
  obtain ⟨hx,hy,hz⟩ := hc p.1 hp
  have hu : δ ≤ Y₀ p.1 w + K (w,p) := by
    rw [← hk p hp hn,add_sub_cancel]
    exact (hb _ (Ioc_subset_Icc_self hp)).1.trans (hb _ (Ioc_subset_Icc_self hp)).2.1
  have hi := Update.controlled (hh p hp hn) hd ⟨hx,hy.trans hz⟩ ⟨hx.trans hy,hz⟩ hu
  unfold corrJump after
  split
  · exact hi
  exact (correction_nn _).trans hi

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.corr_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.correction_finite

