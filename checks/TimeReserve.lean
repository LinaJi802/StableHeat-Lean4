import checks.LowerLoss
import checks.TerminalWeight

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

def total (U V : Track Ω) (t : ℝ) (w : Ω) := U t w + V t w
def balance (U V : Track Ω) (t : ℝ) (w : Ω) := total U V t w - gross U V t w
def cash (P : Measure Ω) (W : Ω → ℝ) (U : Track Ω) (t : ℝ) :=
  ∫ w, W w * U t w ∂P

lemma total_fair (h : Bright P ℱ T U) (g : Bright P ℱ T V) :
    Fair P ℱ T (total U V) := by
  refine ⟨fun s hs w => add_nonneg (h.nonneg _ hs w) (g.nonneg _ hs w),
    fun s hs => (h.read _ hs).add (g.read _ hs),fun s hs => (h.int _ hs).add (g.int _ hs),?_⟩
  intro s t hs hst ht W hw
  have hl : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hr : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  simp only [total,mul_add]
  rw [integral_add (hw.prod_int (h.int _ hr)) (hw.prod_int (g.int _ hr)),
    integral_add (hw.prod_int (h.int _ hl)) (hw.prod_int (g.int _ hl)),
    h.law _ _ hs hst ht W hw,g.law _ _ hs hst ht W hw]

lemma balance_int (h : Bright P ℱ T U) (g : Bright P ℱ T V) (hs : s ∈ Ico (0:ℝ) T) :
    Integrable (balance U V s) P :=
  ((total_fair h g).int _ hs).sub (gross_int h g hs)

lemma cash_eq (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : s ∈ Ico (0:ℝ) T) (hw : Weight ℱ P s W) :
    cash P W (balance U V) s = cash P W (total U V) s - priced P U V W s := by
  simp only [cash,balance,mul_sub,priced]
  exact integral_sub (hw.prod_int ((total_fair h g).int _ hs)) (hw.prod_int (gross_int h g hs))

lemma cost_difference (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) :
    (∫ w, W w * costEdge U V w s t ∂P) =
      cash P W (balance U V) t - cash P W (balance U V) s := by
  rw [(expected_loss h g hs hst ht hw).2,
    cash_eq h g ⟨hs.trans hst,ht⟩ (hw.later hst),cash_eq h g ⟨hs,hst.trans_lt ht⟩ hw,
    show cash P W (total U V) t = cash P W (total U V) s from
      (total_fair h g).law _ _ hs hst ht W hw]
  ring

lemma masked (hw : Weight ℱ P s W) (hA : MeasurableSet[ℱ s] A) :
    Weight ℱ P s (A.indicator W) := by
  obtain ⟨B,hB⟩ := hw.bound
  refine ⟨hw.past.indicator hA,B,?_⟩
  filter_upwards [hB] with w hb
  by_cases he : w ∈ A
  · rwa [indicator_of_mem he]
  rw [indicator_of_notMem he,abs_zero]
  exact (abs_nonneg _).trans hb

end Details

end Manuscript

#print axioms Manuscript.Details.total_fair
#print axioms Manuscript.Details.cash_eq
#print axioms Manuscript.Details.cost_difference
#print axioms Manuscript.Details.masked

