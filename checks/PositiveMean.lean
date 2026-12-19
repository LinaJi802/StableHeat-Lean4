import checks.PositiveWeights
import checks.JumpLoss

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

structure Bright (P : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) (U : Track Ω) : Prop
    extends Fair P ℱ T U where
  pos : ∀ t ∈ Ico (0:ℝ) T, ∀ w, 0 < U t w

def gross (U V : Track Ω) (t : ℝ) (w : Ω) := √(U t w)*√(V t w)
def costEdge (U V : Track Ω) (w : Ω) (l r : ℝ) :=
  gap (U l w) (V l w) (U r w) (V r w)

omit m in
lemma gross_nn (U V : Track Ω) (s w) : 0 ≤ gross U V s w :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

lemma gross_le (h : Bright P ℱ T U) (g : Bright P ℱ T V) (hs : s ∈ Ico (0:ℝ) T)
    (w) : gross U V s w ≤ U s w + V s w := by
  unfold gross
  nlinarith only [sq_nonneg (√(U s w) - √(V s w)),
    Real.sq_sqrt (h.nonneg _ hs w),Real.sq_sqrt (g.nonneg _ hs w),
    h.nonneg _ hs w,g.nonneg _ hs w]

lemma Bright.meas (h : Bright P ℱ T U) (hs : s ∈ Ico (0:ℝ) T) : Measurable (U s) :=
  (h.read _ hs).mono (ℱ.le _) le_rfl

lemma gross_int (h : Bright P ℱ T U) (g : Bright P ℱ T V) (hs : s ∈ Ico (0:ℝ) T) :
    Integrable (gross U V s) P := by
  apply ((h.int _ hs).add (g.int _ hs)).mono'
    ((h.meas hs).sqrt.mul (g.meas hs).sqrt).aestronglyMeasurable
  filter_upwards with w
  change ‖gross U V s w‖ ≤ _
  rw [Real.norm_of_nonneg (gross_nn U V s w)]
  exact gross_le h g hs w

lemma reserved (h : Bright P ℱ T U) (g : Bright P ℱ T V) (hs : s ∈ Ico (0:ℝ) T) :
    Integrable (fun w => Geometric.slope (U s w) (V s w) * U s w) P := by
  have hm : Measurable (fun w => Geometric.slope (U s w) (V s w)) :=
    (g.meas hs).sqrt.div (measurable_const.mul (h.meas hs).sqrt)
  apply (gross_int h g hs).mono' (hm.mul (h.meas hs)).aestronglyMeasurable
  filter_upwards with w
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (slope_nn _ _) (h.nonneg _ hs w)),gross,
    ← slope_sum (h.pos _ hs w) (g.pos _ hs w)]
  exact le_add_of_nonneg_right (mul_nonneg (slope_nn _ _) (g.nonneg _ hs w))

lemma charged (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) :
    Integrable (fun w => W w * (Geometric.slope (U s w) (V s w)*U t w)) P ∧
    (∫ w, W w * (Geometric.slope (U s w) (V s w)*U t w) ∂P) =
      ∫ w, W w * (Geometric.slope (U s w) (V s w)*U s w) ∂P := by
  have hk : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have ha : Measurable[ℱ s] (fun w => Geometric.slope (U s w) (V s w)) :=
    (g.read _ hk).sqrt.div (measurable_const.mul (h.read _ hk).sqrt)
  have hi := (h.toFair.weighted hs hst ht ha (fun _ => slope_nn _ _) (reserved h g hk)).1
  refine ⟨hw.prod_int hi,?_⟩
  have hh (R) (hR : Weight ℱ P s R) (hn : ∀ w, 0 ≤ R w) :
      (∫ w, R w * (Geometric.slope (U s w) (V s w)*U t w) ∂P) =
        ∫ w, R w * (Geometric.slope (U s w) (V s w)*U s w) ∂P := by
    simp_rw [← mul_assoc]
    apply (h.toFair.weighted hs hst ht (hR.past.mul ha)
      (fun w => mul_nonneg (hn w) (slope_nn _ _)) ?_).2
    simpa only [Pi.mul_apply,mul_assoc] using hR.prod_int (reserved h g hk)
  have he := hh _ hw.plus (fun _ => le_max_right _ _)
  have hf := hh _ hw.minus.plus (fun _ => le_max_right _ _)
  have hm (b : ℝ) (hb : Integrable (fun w => Geometric.slope (U s w) (V s w)*U b w) P) :
      (∫ w, W w * (Geometric.slope (U s w) (V s w)*U b w) ∂P) =
        (∫ w, max (W w) 0 * (Geometric.slope (U s w) (V s w)*U b w) ∂P) -
          ∫ w, max (-W w) 0 * (Geometric.slope (U s w) (V s w)*U b w) ∂P := by
    rw [← integral_sub (hw.plus.prod_int hb) (hw.minus.plus.prod_int hb)]
    exact integral_congr_ae (ae_of_all _ fun w => by
      dsimp only
      rw [← sub_mul,show max (W w) 0 - max (-W w) 0 = W w by grind])
  rw [hm t hi,hm s (reserved h g hk),he,hf]

end Details

end Manuscript

#print axioms Manuscript.Details.gross_int
#print axioms Manuscript.Details.reserved
#print axioms Manuscript.Details.charged

