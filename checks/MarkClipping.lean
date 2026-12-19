import checks.GuardedMarkBound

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


open Joint

def absoluteFee (J : Fee Ω) (q : Ω × Mark) := |J q|
def shortPlus (J : Fee Ω) (n : ℕ) (q : Ω × Mark) :=
  if |J q| ≤ n then max (J q) 0 else 0
def shortMinus (J : Fee Ω) (n : ℕ) (q : Ω × Mark) :=
  if |J q| ≤ n then max (-J q) 0 else 0
def markedClip (N : Noise a P ℱ) (T : ℝ) (J : Fee Ω) (n : ℕ) :=
  mixFee 1 (-1) (paidUntil (sumGuard N T (absoluteFee J) n) (shortPlus J n))
    (paidUntil (sumGuard N T (absoluteFee J) n) (shortMinus J n))

lemma absFee_mark (hm : MarkReal ℱ J) : MarkReal ℱ (absoluteFee J) :=
  hm.unary (f := fun x => |x|) (show Measurable (fun t : ℝ => |t|) by fun_prop)

lemma shortPlus_mark (hm : MarkReal ℱ J) (n : ℕ) : MarkReal ℱ (shortPlus J n) := by
  refine hm.unary (f := fun x => if |x| ≤ n then max x 0 else 0) ?_
  exact Measurable.ite (measurableSet_le (show Measurable (fun t : ℝ => |t|) by fun_prop) measurable_const)
    (measurable_id'.max measurable_const) measurable_const

lemma shortMinus_mark (hm : MarkReal ℱ J) (n : ℕ) : MarkReal ℱ (shortMinus J n) := by
  refine hm.unary (f := fun x => if |x| ≤ n then max (-x) 0 else 0) ?_
  exact Measurable.ite (measurableSet_le (show Measurable (fun t : ℝ => |t|) by fun_prop) measurable_const)
    (measurable_id'.neg.max measurable_const) measurable_const

omit m in
lemma shortPlus_bound (J : Fee Ω) (n : ℕ) (q : Ω × Mark) :
    0 ≤ shortPlus J n q ∧ shortPlus J n q ≤ absoluteFee J q ∧ shortPlus J n q ≤ n := by
  unfold shortPlus absoluteFee
  have h := max_le (le_abs_self (J q)) (abs_nonneg _)
  split
  next he => exact ⟨le_max_right _ _,h,h.trans he⟩
  exact ⟨le_rfl,abs_nonneg _,Nat.cast_nonneg _⟩

omit m in
lemma shortMinus_bound (J : Fee Ω) (n : ℕ) (q : Ω × Mark) :
    0 ≤ shortMinus J n q ∧ shortMinus J n q ≤ absoluteFee J q ∧ shortMinus J n q ≤ n := by
  unfold shortMinus absoluteFee
  have h := max_le (neg_le_abs (J q)) (abs_nonneg _)
  split
  next he => exact ⟨le_max_right _ _,h,h.trans he⟩
  exact ⟨le_rfl,abs_nonneg _,Nat.cast_nonneg _⟩

lemma markedClip_eq (N : Noise a P ℱ) (T : ℝ) (J : Fee Ω) (n : ℕ) (q : Ω × Mark) :
    markedClip N T J n q =
      if q.2.1 ≤ sumGuard N T (absoluteFee J) n q.1 ∧ |J q| ≤ n then J q else 0 := by
  unfold markedClip mixFee paidUntil shortPlus shortMinus
  by_cases ht : q.2.1 ≤ sumGuard N T (absoluteFee J) n q.1
  · by_cases he : |J q| ≤ n
    · simp only [ht,he,ite_true,and_self,one_mul,neg_one_mul]
      rcases le_total 0 (J q) with h|h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),neg_zero,add_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,neg_neg]
    simp [ht,he]
  simp [ht]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.absFee_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.shortPlus_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.shortMinus_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.shortPlus_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.shortMinus_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.markedClip_eq

