import checks.DiscountedMoment

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Event Bᵤ in Step 5. The terminal condition b⁻² ≤ exp(-b Y)
is written this way to keep one observable for both steps. -/
open Classical
variable {Y L' j g : ℝ → ℝ} {u M : ℝ}

def active (a b L M T u : ℝ) (Y L' j : ℝ → ℝ) : Prop :=
  gate L T M Y L' u ∧ u < T ∧ 0 < chi (price a b) (u-L) j u

def accepted (a b L M T u : ℝ) (Y L' j : ℝ → ℝ) (E : ℝ) : Prop :=
  active a b L M T u Y L' j ∧ exp (L' u) ≤ b ∧ (b^2)⁻¹ ≤ E

def account (a b L M T u : ℝ) (Y L' j : ℝ → ℝ) :=
  if active a b L M T u Y L' j then exp (L' u) else 0

def retained (a b L M T u : ℝ) (Y L' j : ℝ → ℝ) (E : ℝ) : ℝ :=
  if accepted a b L M T u Y L' j E then 1 else 0

lemma threshold (hb : 0 < b) (x) :
    (b^2)⁻¹ ≤ exp (-(b*x)) ↔ x ≤ 2*log b/b := by
  rw [← exp_log (show 0 < (b^2)⁻¹ by positivity),log_inv,log_pow,exp_le_exp,neg_le_neg_iff,
    le_div_iff₀ hb,mul_comm x]
  norm_num

lemma account_nn (a b L M T u Y L' j) : 0 ≤ account a b L M T u Y L' j := by
  unfold account
  split <;> positivity

lemma retained_range (a b L M T u Y L' j E) : retained a b L M T u Y L' j E ∈ Icc 0 1 := by
  unfold retained
  split <;> constructor <;> norm_num

lemma retained_eq {E : ℝ} (hb : 0 < b)
    (hp : 0 < v) (hl : L' u = log v) (he : E = exp (-(b*x))) :
    retained a b L M T u Y L' j E =
      if gate L T M Y L' u ∧ u < T ∧ 0 < chi (price a b) (u-L) j u ∧
        v ≤ b ∧ x ≤ 2*log b/b then 1 else 0 := by
  simp only [retained,accepted,active,he,hl,threshold hb,exp_log hp,and_assoc]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.threshold
#print axioms StableHeat.Growth.Sampling.account_nn
#print axioms StableHeat.Growth.Sampling.retained_eq

