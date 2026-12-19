import checks.PureControl

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}
variable {H : ℝ → Set Ω} {k : ℝ} {I : Fee Ω}

def WithinBudget (P : Measure Ω) (N : Noise a P ℱ) (s t : ℝ) (W : Ω → ℝ)
    (U V : Track Ω) (H : ℝ → Set Ω) (K k : ℝ) : Prop :=
  (∀ l ∈ Icc s t, ∀ᵐ w ∂P, w ∈ H l → total U V l w ≤ k) ∧
  ∃ G J, PureControl P N s t W G J ∧
    ∀ l r, s ≤ l → l ≤ r → r ≤ t → ∀ᵐ w ∂P, w ∈ H l →
      costEdge U V w l r ≤ G w l r + K * excess (total U V) k r w

omit [IsProbabilityMeasure P] in
lemma retained_limit (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : s ∈ Ico (0:ℝ) T) (hw : Weight ℱ P s W) (H : ℝ → Set Ω) (K : ℝ) :
    Tendsto (fun k : ℕ => retained P U V H W K k s) atTop
      (𝓝 (cash P ((H s).indicator W) (balance U V) s)) := by
  have he := (excess_vanish (total_fair h g) hs hw).const_mul K
  rw [mul_zero] at he
  simpa only [retained,sub_zero] using!
    (tendsto_const_nhds (x := cash P ((H s).indicator W) (balance U V) s)).sub he

theorem clipped_loss (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    (hm : MarkReal ℱ D) (hd : ∀ z, 0 ≤ D z) (hL : AtPoints P N s t (costEdge U V) D)
    (hH : Antitone H) (hA : ∀ r, MeasurableSet[ℱ r] (H r)) (hK : 0 ≤ K)
    (hcov : ∀ᶠ k : ℕ in atTop, WithinBudget P N s t W U V H K k) :
    cash P ((H t).indicator W) (balance U V) t -
      cash P ((H s).indicator W) (balance U V) s ≤ bill P a s t W D := by
  have hi := (marked_cost h g hs hst ht hw hn hm hd hL).1
  refine le_of_tendsto ((retained_limit h g ⟨hs.trans hst,ht⟩ (hw.later hst) H K).sub
    (retained_limit h g ⟨hs,hst.trans_lt ht⟩ hw H K)) ?_
  filter_upwards [hcov] with k hk
  obtain ⟨hc,G,J,hg,he⟩ := hk
  have hu := saved_mesh h g hs hst ht hw hn hH hA (Nat.cast_nonneg k) hK
    hg.meas hg.nonneg hc he
  exact lower_loss hs hst hw hn hm hL hi hg.law hg.int (fun n => (hu n).1) (fun n => (hu n).2)

omit [IsProbabilityMeasure P] in
lemma indicator_limit {S : ℕ → Set Ω} {L : Track Ω}
    (hi : Integrable (L s) P) (hw : Weight ℱ P s W)
    (hm : ∀ n, MeasurableSet[ℱ s] (S n)) (he : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ S n) :
    Tendsto (fun n => cash P ((S n).indicator W) L s) atTop (𝓝 (cash P W L s)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖W w * L s w‖)
    (fun n => ((masked hw (hm n)).prod_int hi).aestronglyMeasurable)
    (hw.prod_int hi).norm (fun n => ae_of_all _ fun w => ?_) ?_
  · by_cases hn : w ∈ S n
    · rw [indicator_of_mem hn]
    rw [indicator_of_notMem hn,zero_mul,norm_zero]
    exact norm_nonneg _
  filter_upwards [he] with w hh
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh] with n hn
  rw [indicator_of_mem hn]

end Details

end Manuscript

#print axioms Manuscript.Details.retained_limit
#print axioms Manuscript.Details.clipped_loss
#print axioms Manuscript.Details.indicator_limit

