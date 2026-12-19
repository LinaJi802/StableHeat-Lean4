import checks.NextRecorded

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
/-- Shifting each of the original finite bins gives an exact representation
    for every time simultaneously. Its allocation to bins may differ from
    that of the independent configuration in strong_restart. -/
def shifted (s : ℝ) (w : World) : World :=
  fun i => ⟨recent s (w i : Measure Mark), by unfold recent; infer_instance⟩

theorem shifted_N (s : ℝ) (w : World) : N (shifted s w) = recent s (N w) := by
  ext D hD
  rw [recent_apply _ hD,N,N,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  exact tsum_congr fun i => recent_apply _ hD _

lemma shifted_meas {E : Type*} [MeasurableSpace E] {σ : E → ℝ} {W : E → World}
    (hσ : Measurable σ) (hw : Measurable W) :
    Measurable (fun e => shifted (σ e) (W e)) := by
  refine Measurable.of_eval fun i => Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun D hD => ?_)
  change Measurable (fun e => recent (σ e) (W e i : Measure Mark) D)
  let H (e) := rewind (σ e) ⁻¹' D ∩ later (σ e)
  have hm (e) : MeasurableSet (H e) := ((rewind_meas _) hD).inter (later_meas _)
  have he : (fun e => recent (σ e) (W e i : Measure Mark) D) =
      fun e => ∫⁻ p, (H e).indicator 1 p ∂(W e i : Measure Mark) := by
    funext e
    rw [recent_apply _ hD,lintegral_indicator_one (hm e)]
  rw [he]
  refine mbin ((measurable_pi_apply i).comp hw) (F := fun e => (H e).indicator 1) ?_
  have hi : MeasurableSet {z : E × Mark | z.2 ∈ H z.1} := by
    simp only [H,mem_inter_iff,mem_preimage,later_iff]
    exact (((measurable_snd.fst.sub (hσ.comp measurable_fst)).prodMk measurable_snd.snd) hD).inter
      (measurableSet_lt (hσ.comp measurable_fst) measurable_snd.fst)
  exact measurable_one.indicator hi

lemma continue_all (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    Continuation a d μ ω s (state a d μ s ω) (shifted s ω) :=
  ⟨ha,hs,h.raw ha hd _,shifted_N _ _⟩

lemma raw_split (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ht : s < t) {A : Set ℝ} (hA : MeasurableSet A) :
    rawState a d μ t ω A = first a d (state a d μ s ω) (t-s) A +
      ∫⁻ p in later s, response a d μ t ω p A ∂N ω := by
  have hr := (continue_all h ha hd hs).first_eq (sub_pos.mpr ht) hA
  rw [add_sub_cancel] at hr
  rw [rawState_apply _ _ _ _ _ hA,hr,add_assoc,add_comm (∫⁻ p in (later s)ᶜ, _ ∂N ω),
    lintegral_add_compl _ (later_meas _)]

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.shifted_N
#print axioms Manuscript.Details.FindMark.shifted_meas
#print axioms Manuscript.Details.FindMark.continue_all
#print axioms Manuscript.Details.FindMark.raw_split

