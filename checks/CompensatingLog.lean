import checks.DebitConvergence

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


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable {ε : ℝ} {Q' : Measure Ω}

def realLog (ρ : Ω × Mark → ℝ≥0∞) (q : Ω × Mark) := log (ρ q).toReal
def logBill (ρ ρ' : Ω × Mark → ℝ≥0∞) (q : Ω × Mark) :=
  (ρ' q).toReal * realLog ρ q - ((ρ q).toReal - 1)

def onBand (s : ℝ) (τ : Ω → ℝ) (J : Fee Ω) := paidUntil τ (after s J)

def logPart (s : ℝ) (X : Track Ω) (r : ℝ) (w : Ω) :=
  log (X r w) - log (X (min r s) w)

def logFloor (s ε : ℝ) (X : Track Ω) (r : ℝ) (w : Ω) :=
  floorLog ε (X r w) - floorLog ε (X (min r s) w)

def multiplicativeGap (X₀ : Track Ω) (J : Fee Ω) (ρ : Ω × Mark → ℝ≥0∞)
    (q : Ω × Mark) := 0 < (ρ q).toReal ∧
      pastValue X₀ q + J q = pastValue X₀ q * (ρ q).toReal

lemma logBill_mark (h : MarkTest ℱ ρ) (h' : MarkTest ℱ ρ') : MarkReal ℱ (logBill ρ ρ') :=
  ((mark_rate h').mul ((mark_rate h).unary Real.measurable_log)).sub
    ((mark_rate h).sub (MarkReal.const ℱ 1))

omit m in
lemma stepBill_eq {q : Ω × Mark} (hg : multiplicativeGap X₀ J ρ q)
    (he : 0 < ε) (hx : ε ≤ pastValue X₀ q) (ρ' : Ω × Mark → ℝ≥0∞) :
    stepBill ρ' ε X₀ J q = (ρ' q).toReal * stepAt ε X₀ J q - ((ρ q).toReal - 1) := by
  have hv := one_log_step he hx hg.2 (ρ' q).toReal (stepAt ε X₀ J q)
  unfold stepBill
  linarith only [hv]

omit m in
lemma log_local_limit {q : Ω × Mark} (hg : multiplicativeGap X₀ J ρ q)
    (hd : 0 < δ) (hx : δ ≤ pastValue X₀ q) (ρ' : Ω × Mark → ℝ≥0∞) :
    ∀ᶠ n in atTop, (stepAt (gapFloor (δ/2) n) X₀ J q = realLog ρ q) ∧
      stepBill ρ' (gapFloor (δ/2) n) X₀ J q = logBill ρ ρ' q := by
  filter_upwards [gapFloor_small (δ/2) (mul_pos (hd.trans_le hx) hg.1)] with n hn
  have he := gapFloor_pos (half_pos hd) n
  have hu := (min_le_left (δ/2) (1/((n:ℝ)+1))).trans ((half_le_self hd.le).trans hx)
  have hv : stepAt (gapFloor (δ/2) n) X₀ J q = realLog ρ q :=
    logStep_eq he hu hg.1 hg.2 hn
  exact ⟨hv,by rw [stepBill_eq hg he hu,hv]; rfl⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.logBill_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.stepBill_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.log_local_limit

