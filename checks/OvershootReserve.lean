import checks.TimeReserve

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

def excess (L : Track Ω) (k t : ℝ) (w : Ω) := max (L t w - k) 0

lemma excess_int (h : Fair P ℱ T L) (hs : s ∈ Ico (0:ℝ) T) (hk : 0 ≤ k) :
    Integrable (excess L k s) P := by
  have hm : Measurable (excess L k s) :=
    (((h.read _ hs).mono (ℱ.le _) le_rfl).sub measurable_const).max measurable_const
  apply (h.int _ hs).mono' hm.aestronglyMeasurable
  filter_upwards with w
  rw [excess,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hk) (h.nonneg _ hs w)

lemma excess_edge (h : Fair P ℱ T L) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w) (hk : 0 ≤ k)
    (hA : MeasurableSet[ℱ s] A) (hc : ∀ᵐ w ∂P, w ∈ A → L s w ≤ k) :
    cash P (A.indicator W) (excess L k) t ≤
      cash P W (excess L k) t - cash P W (excess L k) s := by
  have hl : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hr : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  let B := {w | k < L s w}
  have hb : Weight ℱ P s (B.indicator W) :=
    masked hw (measurableSet_lt measurable_const (h.read _ hl))
  have hie := hw.prod_int (excess_int h hl hk)
  have hit := hw.prod_int (excess_int h hr hk)
  have hia := (masked hw hA).prod_int (excess_int h hr hk)
  have hu := hb.prod_int (h.int _ hr)
  have hv := hb.prod_int (h.int _ hl)
  have he : ∀ᵐ w ∂P, A.indicator W w * excess L k t w + W w * excess L k s w +
      (B.indicator W w * L t w - B.indicator W w * L s w) ≤ W w * excess L k t w := by
    filter_upwards [hc] with w hc'
    by_cases hb : w ∈ B
    · have hp : k < L s w := hb
      rw [indicator_of_notMem (show w ∉ A from fun ha => hp.not_ge (hc' ha)),
        indicator_of_mem hb,zero_mul,zero_add,excess,max_eq_left (sub_nonneg.mpr hp.le)]
      unfold excess
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (L t w - k) 0) (hn w)]
    have hp : L s w ≤ k := not_lt.mp hb
    rw [indicator_of_notMem hb,zero_mul,zero_mul,sub_zero,add_zero,excess,excess,
      max_eq_right (sub_nonpos.mpr hp),mul_zero,add_zero]
    by_cases ha : w ∈ A
    · rw [indicator_of_mem ha]
    rw [indicator_of_notMem ha,zero_mul]
    exact mul_nonneg (hn w) (le_max_right _ _)
  have hi := integral_mono_ae ((hia.add hie).add (hu.sub hv)) hit he
  simp only [Pi.add_apply,Pi.sub_apply] at hi
  rw [integral_add (show Integrable (fun w => A.indicator W w * excess L k t w +
      W w * excess L k s w) P from hia.add hie)
      (show Integrable (fun w => B.indicator W w * L t w - B.indicator W w * L s w) P
        from hu.sub hv), integral_add hia hie,integral_sub hu hv,h.law _ _ hs hst ht _ hb,
    sub_self,add_zero] at hi
  exact le_sub_iff_add_le.mpr hi

theorem excess_vanish (h : Fair P ℱ T L) (hs : s ∈ Ico (0:ℝ) T) (hw : Weight ℱ P s W) :
    Tendsto (fun n : ℕ => cash P W (excess L n) s) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence
    (bound := fun w => ‖W w * L s w‖)
    (F := fun n : ℕ => fun w => W w * excess L n s w)
    (f := fun _ => 0) (fun n => (hw.prod_int (excess_int h hs (Nat.cast_nonneg n))).aestronglyMeasurable)
    (hw.prod_int (h.int _ hs)).norm (fun n => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · simpa only [cash,integral_zero] using he
  · rw [norm_mul,norm_mul,excess,Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (h.nonneg _ hs w)]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (Nat.cast_nonneg _))
      (h.nonneg _ hs w)) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L s w))]
      with n hn
    rw [excess,max_eq_right (sub_nonpos.mpr hn),mul_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.excess_int
#print axioms Manuscript.Details.excess_edge
#print axioms Manuscript.Details.excess_vanish

