import checks.FiberModel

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

def ratioLog (X Y : Track Ω) (r : ℝ) (w : Ω) := log (X r w) - log (Y r w)

def signedLog (N : Noise a P ℱ) (s : ℝ) (X Y : Track Ω) (E : Fee Ω) (r : ℝ) (w : Ω) :=
  -(1/9) * (ratioLog X Y r w - ratioLog X Y (min r s) w) + collected N (corrJump s E) r w

def previousLog (N : Noise a P ℱ) (s : ℝ) (X X₀ Y Y₀ : Track Ω) (E : Fee Ω) (r : ℝ)
    (w : Ω) :=
  -(1/9) * (ratioLog X₀ Y₀ r w - if s < r then ratioLog X Y s w else ratioLog X₀ Y₀ r w) +
    oldCollected N (corrJump s E) r w

def likeJump (s : ℝ) (E : Fee Ω) := after s (fun q => log (factor (8/9) (E q)))

lemma collected_quiet (N : Noise a P ℱ) (E : Fee Ω) (hr : r ≤ s) (w : Ω) :
    collected N (corrJump s E) r w = 0 := by
  have h : receipts N (corrJump s E) 0 r w = 0 := by
    unfold receipts tally
    apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem (markSpan_meas 0 r)] with p hp
    simp [corrJump,after,not_lt.mpr (show p.1 ≤ s from hp.2.trans hr)]
  simp [collected,h]

lemma signedLog_quiet (N : Noise a P ℱ) (X Y : Track Ω) (E : Fee Ω) (hr : r ≤ s) (w : Ω) :
    signedLog N s X Y E r w = 0 := by
  simp [signedLog,min_eq_left hr,collected_quiet N E hr]

include M

lemma GapModel.ratio_read (hr : r ∈ Icc (0:ℝ) T) :
    Measurable[ℱ r] (ratioLog X Y r) :=
  (M.gap.trace.read r hr).log.sub (M.low.trace.read r hr).log

lemma GapModel.signed_read (hs : 0 ≤ s) (hr : r ∈ Icc (0:ℝ) T) :
    Measurable[ℱ r] (signedLog N s X Y E r) := by
  have hm : min r s ∈ Icc (0:ℝ) T := ⟨le_min hr.1 hs,(min_le_left r s).trans hr.2⟩
  exact (measurable_const.mul ((M.ratio_read hr).sub
    ((M.ratio_read hm).mono (ℱ.mono (min_le_left _ _)) le_rfl))).add
    (collected_adapted N (corr_mark M.mark s) r)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.signedLog_quiet
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signed_read

