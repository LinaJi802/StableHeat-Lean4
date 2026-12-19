import checks.RecordedUpdate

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
lemma state_between (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ht : s ≤ t) (he : ∀ q, Selected (N ω) (actual a d F μ ω) q → q.1 ≤ t → q.1 ≤ s) :
    state a d μ t ω = trimState (first a d (state a d μ s ω) (t-s)) := by
  rcases ht.eq_or_lt with hh|hh
  · subst t
    rw [sub_self]
    have hi : first a d (state a d μ s ω) 0 = (state a d μ s ω : Measure ℝ) := by
      simp [Cut.first,survival,diffuse]
    rw [hi]
    exact FiniteMeasure.toMeasure_injective (trimState_eq _ (measure_lt_top _ _)).symm
  apply congrArg trimState
  ext A hA
  rw [raw_split h ha hd hs hh hA]
  have hz : (fun q => response a d μ t ω q A) =ᵐ[(N ω).restrict (later s)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae h.marks,ae_restrict_mem (later_meas s)] with q hq hv
    by_contra hn
    obtain ⟨hp,hpt⟩ := response_active hq.2.1.1 hn F
    exact ((later_iff _ _).mp hv).not_ge (he q hp hpt)
  rw [lintegral_congr_ae hz,lintegral_zero,add_zero]

variable {E : Type*} [MeasurableSpace E] {σ δ : E → ℝ} {V : E → State} {Z : E → Mark}

lemma first_meas (a) (hδ : Measurable δ) (hσ : Measurable σ) (hv : Measurable V) :
    Measurable (fun e => first a (δ e) (V e) (σ e)) := by
  refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
  simp only [Cut.first,smul_apply,smul_eq_mul]
  exact (show Measurable (fun e => survival a (δ e) (σ e)) by unfold survival kill; fun_prop).mul
    ((Measure.measurable_coe hD).comp (mdiffuse hσ hv))

lemma afterPoint_meas (a) (hδ : Measurable δ) (hσ : Measurable σ) (hv : Measurable V) (hz : Measurable Z) :
    Measurable (fun e => afterPoint a (δ e) (σ e) (V e) (Z e)) := by
  apply mtrimState.comp
  refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
  simp only [add_apply,smul_apply,smul_eq_mul]
  exact ((Measure.measurable_coe hD).comp (first_meas _ hδ (hz.fst.sub hσ) hv)).add
    ((ask_meas a hδ hσ hv hz).mul ((Measure.measurable_coe hD).comp
      (Measure.measurable_dirac.comp hz.snd.fst)))

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.state_between
#print axioms Manuscript.Details.FindMark.first_meas
#print axioms Manuscript.Details.FindMark.afterPoint_meas

