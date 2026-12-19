import checks.OvershootReserve

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Geometric
variable {L : Track Ω} {H : ℝ → Set Ω} {G : Edges Ω} {k : ℝ}

def retained (P : Measure Ω) (U V : Track Ω) (H : ℝ → Set Ω) (W : Ω → ℝ) (K k t : ℝ) :=
  cash P ((H t).indicator W) (balance U V) t - K * cash P W (excess (total U V) k) t

lemma mask_mono (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : s ∈ Ico (0:ℝ) T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    {B : Set Ω} (ha : MeasurableSet[ℱ s] A) (hb : MeasurableSet[ℱ s] B) (hba : B ⊆ A) :
    cash P (B.indicator W) (balance U V) s ≤ cash P (A.indicator W) (balance U V) s := by
  apply integral_mono ((masked hw hb).prod_int (balance_int h g hs))
    ((masked hw ha).prod_int (balance_int h g hs))
  intro w
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (gross_le h g hs w))
  by_cases he : w ∈ B
  · rw [indicator_of_mem he,indicator_of_mem (hba he)]
  rw [indicator_of_notMem he]
  exact indicator_nonneg (fun x _ => hn x) _

lemma saved_int (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    (hm : Measurable (fun w => G w s t)) (hg : ∀ w, 0 ≤ G w s t) :
    Integrable (fun w => W w * saved (costEdge U V) G w s t) P := by
  have hi := (expected_loss h g hs hst ht hw).1
  have hl : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hr : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  have hh : Measurable (fun w => costEdge U V w s t) :=
    gap_meas (h.meas hl) (g.meas hl) (h.meas hr) (g.meas hr)
  apply hi.mono' (hw.meas.mul (hh.min hm)).aestronglyMeasurable
  filter_upwards with w
  simp only [Pi.mul_apply,costEdge]
  rw [Real.norm_of_nonneg (mul_nonneg (hn w) (le_min (gap_nn _ _ _ _) (hg w)))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hn w)

lemma recover_edge (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    (hA : MeasurableSet[ℱ s] A) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hm : Measurable (fun w => G w s t)) (hg : ∀ w, 0 ≤ G w s t)
    (hedge : ∀ᵐ w ∂P, w ∈ A → costEdge U V w s t ≤
      G w s t + K * excess (total U V) k t w) :
    (∫ w, A.indicator W w * costEdge U V w s t ∂P) ≤
      (∫ w, W w * saved (costEdge U V) G w s t ∂P) +
      K * cash P (A.indicator W) (excess (total U V) k) t := by
  have hu := saved_int h g hs hst ht hw hn hm hg
  have hv := ((masked hw hA).prod_int
    (excess_int (total_fair h g) ⟨hs.trans hst,ht⟩ hk)).const_mul K
  rw [cash,← integral_const_mul,← integral_add hu hv]
  apply integral_mono_ae (expected_loss h g hs hst ht (masked hw hA)).1 (hu.add hv)
  filter_upwards [hedge] with w he
  simp only [Pi.add_apply]
  by_cases ha : w ∈ A
  · simp only [indicator_of_mem ha,saved]
    rw [mul_left_comm K,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hn w)
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (mul_nonneg hK (le_max_right _ _))) (he ha)
  rw [indicator_of_notMem ha,zero_mul,zero_mul,mul_zero,add_zero]
  exact mul_nonneg (hn w) (le_min (gap_nn _ _ _ _) (hg w))

end Details

end Manuscript

#print axioms Manuscript.Details.mask_mono
#print axioms Manuscript.Details.saved_int
#print axioms Manuscript.Details.recover_edge

