import checks.CutCompensated


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

def leftState (a d : ℝ) (μ : State) (ω : World) (r : ℝ) :=
  leftLim (fun t => state a d μ t ω) r

/-- The drift appearing before Proposition 4.3. -/
def leftDrift (a d : ℝ) (μ : State) (F : ℝ → ℝ → ℝ) (ω : World) (r : ℝ) :=
  exp (-eval (leftState a d μ ω r) (F r)) *
    eval (leftState a d μ ω r) (fun y => ψ a d (F r y) - (F r y)^a)

lemma left_state_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    ∀ᵐ ω ∂base a, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      leftState a d μ ω s = state a d μ s ω := by
  filter_upwards [good ha hd μ] with ω hw
  have he := hw.cadlag (zero_lt_one.trans ha.1) hd.le
  have hc : ∀ᵐ s ∂volume, ContinuousAt (fun t => state a d μ (max t 0) ω) s :=
    ae_iff.mpr ((Manuscript.Details.state_jumps he).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hc] with s hs hs'
  have h' : ContinuousAt (fun t => state a d μ t ω) s := by
    refine hs'.congr ?_
    filter_upwards [le_mem_nhds (show 0 < s from hs)] with r hr
    rw [max_eq_left hr]
  exact h'.continuousWithinAt.leftLim_eq

lemma left_drift_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ F) :
    ∀ᵐ ω ∂base a, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      leftDrift a d μ F ω s = -loss a d μ F ω s := by
  filter_upwards [left_state_eq ha hd μ] with ω hw
  filter_upwards [hw] with s hs
  have he : (fun y => ψ a d (F s y) - (F s y)^a) =
      fun y => -discount a d (F s) y := by funext y; rw [discount,neg_sub]
  rw [leftDrift,hs,he,loss,value,transform,SPDE.eval,SPDE.eval,SPDE.eval,integral_neg,mul_neg]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.leftState
#print axioms StableHeat.Cut.Laplace.leftDrift
#print axioms StableHeat.Cut.Laplace.left_state_eq
#print axioms StableHeat.Cut.Laplace.left_drift_eq

