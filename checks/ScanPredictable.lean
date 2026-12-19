import checks.InclusivePrefix

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
variable {n k i j : ℕ} {E : Type*} [MeasurableSpace E] {V : E → State}
  {W : E → World} {L : E → ℝ × State} {σ δ : E → ℝ}

/-- Observe through t for the state and strictly before t for the density. -/
def byCounts (a d : ℝ) (F : Set Mark) (μ : State) : SPDE.Path World :=
  fun t w => scanState a d F μ (inclusive t w) t

def beforeCounts (a d : ℝ) (F : Set Mark) (μ : State) : SPDE.Density World :=
  fun t w => scanDensity a d F μ (history t w) t

lemma byCounts_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) : Measurable (fun e => byCounts a (δ e) F (V e) (σ e) (W e)) :=
  scanState_meas a hδ hf hv (inclusive_meas ht hw) ht

lemma beforeCounts_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) {Y : E → ℝ} (hy : Measurable Y) :
    Measurable (fun e => beforeCounts a (δ e) F (V e) (σ e) (W e) (Y e)) :=
  scanDensity_meas a hδ hf hv (((history_pred a).mono (pred_le _) le_rfl).comp (ht.prodMk hw)) ht hy

lemma byCounts_adapted (a d μ t) (hf : MeasurableSet F) :
    Measurable[flow a t] (byCounts a d F μ t) := by
  let _ := flow a t
  exact scanState_meas _ measurable_const hf measurable_const (inclusive_adapted _ _) measurable_const

lemma beforeCounts_pred (a d μ) (hf : MeasurableSet F) :
    Predictable (flow a) (beforeCounts a d F μ) := by
  let _ : MeasurableSpace (ℝ × World) := pred (flow a)
  exact scanDensity_meas _ measurable_const hf measurable_const ((history_pred a).comp measurable_fst)
    ((pred_time (flow a)).comp measurable_fst) measurable_snd

lemma beforeCounts_nn (a d μ F t w x) : 0 ≤ beforeCounts a d F μ t w x :=
  ENNReal.toReal_nonneg

lemma Run.byCounts_eq (H : Run a d F μ ω) (ht : 0 ≤ t) :
    byCounts a d F μ t ω = state a d μ t ω :=
  ((H.segment (later_meas t).compl (through_segment _)).state_eq ht).trans
    (inclusive_state _ _ _ _ _)

lemma Run.beforeCounts_eq (H : Run a d F μ ω) (t x) :
    beforeCounts a d F μ t ω x = density a d μ t ω x :=
  ((H.segment (pastSet_meas t) (history_segment _)).density_eq t x).trans
    (congrArg ENNReal.toReal (history_limit _ _ _ _ _ _))

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.byCounts_meas
#print axioms Manuscript.Details.FindMark.beforeCounts_meas
#print axioms Manuscript.Details.FindMark.byCounts_adapted
#print axioms Manuscript.Details.FindMark.beforeCounts_pred
#print axioms Manuscript.Details.FindMark.beforeCounts_nn
#print axioms Manuscript.Details.FindMark.Run.byCounts_eq
#print axioms Manuscript.Details.FindMark.Run.beforeCounts_eq

