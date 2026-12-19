import checks.QualifyingEvent

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The discarded parts are bounded pointwise. This uses no
independence between the observations at the two ends of a window. -/
open Classical
variable {Y L' j g : ℝ → ℝ} {u M : ℝ}
variable {H : ℝ → ℝ} {E : ℝ}

lemma Eligible.tails (Q : Eligible a C b l L D M T u Y L' j H g E) :
    yieldAt a b L M T u Y L' j E ≤
      retained a b L M T u Y L' j E + account a b L M T u Y L' j / b + (b^2)⁻¹ := by
  have hb := zero_lt_one.trans Q.b_gt
  have hr := (retained_range a b L M T u Y L' j E).1
  have ha := div_nonneg (account_nn a b L M T u Y L' j) hb.le
  have hi : 0 ≤ (b^2)⁻¹ := by positivity
  by_cases he : gate L T M Y L' u ∧ u < T
  swap
  · rw [yieldAt,ite_eq_right he]
    exact add_nonneg (add_nonneg hr ha) hi
  have hj : Ioc (u-L) u ⊆ Ioc (l/2) T :=
    Ioc_subset_Ioc (by linarith [Q.time.1]) he.2.le
  have hχ := chi_range (price_pos Q.b_gt a) (ae_restrict_of_ae_restrict_of_subset hj Q.nn)
  rcases hχ.1.eq_or_lt with hz|hz
  · rw [yieldAt,ite_eq_left he,← hz,zero_mul]
    exact add_nonneg (add_nonneg hr ha) hi
  have hv : active a b L M T u Y L' j := ⟨he.1,he.2,hz⟩
  by_cases hl : exp (L' u) ≤ b
  swap
  · have hx : 1 ≤ account a b L M T u Y L' j / b := by
      rw [account,ite_eq_left hv,one_le_div hb]
      exact le_of_not_ge hl
    linarith only [Q.paid.2,hx,hr,hi]
  by_cases hy : (b^2)⁻¹ ≤ E
  · have hx : accepted a b L M T u Y L' j E := ⟨hv,hl,hy⟩
    rw [retained,ite_eq_left hx]
    linarith only [Q.paid.2,ha,hi]
  have hn : 0 ≤ E := Q.last he.2 ▸ ((Q.data he.1).values u
    ⟨sub_le_self _ Q.period,le_min le_rfl he.2.le⟩).1
  rw [yieldAt,ite_eq_left he]
  exact (mul_le_of_le_one_left hn hχ.2).trans ((le_of_not_ge hy).trans
    (le_add_of_nonneg_left (add_nonneg hr ha)))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Eligible.tails

