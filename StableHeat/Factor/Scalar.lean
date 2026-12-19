import StableHeat.Ordered.Identity

/-! A deterministic integration-by-parts identity for an absolutely continuous multiplier. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}


structure Scalar (s t : ℝ) (F f : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval F s t
  diff : ∀ᵐ r ∂volume.restrict (Ioo s t), HasDerivAt F (f r) r

namespace Scalar

lemma const (c s t) : Scalar s t (fun _ => c) (fun _ => 0) :=
  ⟨contDiff_const.contDiffOn.absolutelyContinuousOnInterval, ae_of_all _ fun _ => hasDerivAt_const _ _⟩

lemma mul (h : Scalar s t F f) (k : Scalar s t G g) :
    Scalar s t (fun r => F r*G r) (fun r => f r*G r+F r*g r) :=
  ⟨h.ac.fun_mul k.ac,by
    filter_upwards [h.diff,k.diff] with r hr ht
    exact hr.mul ht⟩

lemma sub (h : Scalar s t F f) (k : Scalar s t G g) :
    Scalar s t (fun r => F r-G r) (fun r => f r-g r) :=
  ⟨h.ac.sub k.ac,by
    filter_upwards [h.diff,k.diff] with r hr ht
    exact hr.sub ht⟩

lemma on (h : Scalar s t F f) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) : Scalar a b F f := by
  refine ⟨h.ac.mono ?_,ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)) h.diff⟩
  rw [uIcc_of_le hab,uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

lemma deriv_eq (h : Scalar s t F f) : deriv F =ᵐ[volume.restrict (Ioc s t)] f := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact h.diff.mono fun _ hd => hd.deriv

lemma int (h : Scalar s t F f) (hst : s ≤ t) : IntegrableOn f (Ioc s t) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp h.ac.intervalIntegrable_deriv).congr
    h.deriv_eq

lemma integral (h : Scalar s t F f) (hst : s ≤ t) : (∫ r in Ioc s t, f r) = F t - F s := by
  rw [← integral_congr_ae h.deriv_eq,← intervalIntegral.integral_of_le hst]
  exact h.ac.integral_deriv_eq_sub

lemma primitive (hi : IntegrableOn f (Ioc s t)) (hst : s ≤ t) :
    Scalar s t (fun r => ∫ v in Ioc s r, f v) f := by
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi
  refine ⟨(hh.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)).congr ?_,?_⟩
  · rw [uIcc_of_le hst]
    exact fun r hr => intervalIntegral.integral_of_le hr.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh.ae_hasDerivAt_integral]
    with r hr hd
  refine (hd (mem_uIcc_of_le hr.1.le hr.2.le) s (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr.1] with v hv
  exact (intervalIntegral.integral_of_le (le_of_lt hv)).symm

lemma tail (hi : IntegrableOn f (Ioc s t)) (hst : s ≤ t) (x : ℝ) :
    Scalar s t (fun r => x - ∫ v in Ioc r t, f v) f := by
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi
  let g := fun r => x + ∫ v in t..r, f v
  have hg : AbsolutelyContinuousOnInterval g s t :=
    (Scalar.const x s t).ac.add (hh.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp))
  have he {r} (hr : r ≤ t) : x - (∫ v in Ioc r t, f v) = g r := by
    rw [← intervalIntegral.integral_of_le hr,intervalIntegral.integral_symm]
    simp [g]
  refine ⟨hg.congr ?_,?_⟩
  · rw [uIcc_of_le hst]; exact fun _ hr => (he hr.2).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh.ae_hasDerivAt_integral]
    with r hr hd
  refine ((hd (mem_uIcc_of_le hr.1.le hr.2.le) t (by simp)).const_add x).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hr.2] with v hv
  exact he (le_of_lt hv)

lemma product (h : Scalar s t F f) (hst : s ≤ t) (hg : IntegrableOn g (Ioc s t)) (x : ℝ) :
    (∫ r in Ioc s t, f r * (x - ∫ v in Ioc r t, g v) + F r * g r) =
      F t * x - F s * (x - ∫ v in Ioc s t, g v) := by
  simpa using (h.mul (tail hg hst x)).integral hst

end Scalar
end StableHeat.Growth
