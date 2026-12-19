import checks.Variation

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

/-- A time envelope and its accumulated integral. It may be singular at zero. -/
structure Budget (A b : ℝ → ℝ) : Prop where
  rate : Rate b
  factor : Factor A b
  start : A 0 = 0
  nn : ∀ s, 0 ≤ A s

def portion (A : ℝ → ℝ) (n : ℕ) (s : ℝ) := A s ^ n / n.factorial

lemma Budget.portion_nn (h : Budget A b) (n t) : 0 ≤ portion A n t :=
  div_nonneg (pow_nonneg (h.nn t) _) (Nat.cast_nonneg _)

lemma Budget.rate_n (h : Budget A b) (n) : Rate (fun t => portion A n t * b t) :=
  h.rate.weighted ((h.factor.cont.pow n).div_const _) (h.portion_nn n)

lemma Budget.portion_factor (h : Budget A b) (n) :
    Factor (portion A (n+1)) (fun t => portion A n t * b t) := by
  refine ⟨(h.factor.cont.pow (n+1)).div_const _,?_,(h.rate_n n).int⟩
  intro s hs
  apply (((h.factor.ds s hs).pow (n+1)).div_const (((n+1).factorial):ℝ)).congr_deriv
  rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  unfold portion
  have he : (0:ℝ) < n.factorial := by positivity
  have hp : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
  field_simp

lemma Budget.portion_integral (h : Budget A b) (n) (ht : 0 < t) :
    (∫ s in (0:ℝ)..t, portion A n s * b s) = portion A (n+1) t := by
  rw [(h.portion_factor n).integral ht.le]
  simp [portion,h.start]

lemma Budget.total (h : Budget A b) (t) (ht : 0 < t) : (∫ s in (0:ℝ)..t, b s) = A t := by
  rw [h.factor.integral ht.le,h.start,sub_zero]

end StableHeat.Mix

#print axioms StableHeat.Mix.Budget.portion_nn
#print axioms StableHeat.Mix.Budget.rate_n
#print axioms StableHeat.Mix.Budget.portion_factor
#print axioms StableHeat.Mix.Budget.portion_integral
#print axioms StableHeat.Mix.Budget.total

