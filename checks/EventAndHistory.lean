import checks.GainGivenHistory

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

namespace Zoom
variable (D : Zoom a)
variable {b L R : ℝ} {A : Set Ω}

open Classical in
/-- Add one observed event to the uncompleted history. This allows the
original filtration to be strictly larger than the canonical one. -/
def noteEvent (N : Noise a P ℱ) (X Y : Path Ω) (t : ℝ) (A : Set Ω)
    (w : Ω) : Record × Bool :=
  (past t (encode N X Y w),if w ∈ A then true else false)

lemma note_read (H : Twin N μ η X Y u v) (hA : MeasurableSet[ℱ D.S] A) :
    Measurable[ℱ D.S] (noteEvent N X Y D.S A) :=
  (past_encode N H.high.adapted H.low.adapted D.hS).prodMk
    (Measurable.ite hA measurable_const measurable_const)

omit [IsProbabilityMeasure P] in
lemma event_read (N : Noise a P ℱ) (X Y : Path Ω) (t : ℝ) (A : Set Ω) :
    MeasurableSet[MeasurableSpace.comap
      (remember X Y t (noteEvent N X Y t A)) inferInstance] A := by
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨{p : Snapshot (Record × Bool) | p.2.2.2 = true},
      measurable_snd.snd.snd (measurableSet_singleton true),?_⟩
  ext w
  by_cases hw : w ∈ A <;> simp [remember,noteEvent,hw]

theorem event_bound (q : Share H m₀) (ht : D.S+D.h ≤ 1)
    (hg : IntervalRule a R L b d) (hA : MeasurableSet[ℱ D.S] A)
    (he : ∀ w ∈ A, Admissible d R (D.state (X D.S w)) (D.state (Y D.S w))) :
    (∫ _ in A, L ∂Q₀) ≤ ∫ w in A, gainStep X Y b D.S (D.S+D.h) w ∂Q₀ := by
  have := q.prob
  have hB := D.note_read H hA
  have hb : Measurable[ℱ D.S] (remember X Y D.S (noteEvent N X Y D.S A)) :=
    (H.high.adapted _ D.hS).prodMk ((H.low.adapted _ D.hS).prodMk hB)
  have hi := (q.step_moment D.hS (le_add_of_nonneg_right D.hh.le) ht hg.bound.le).1.integrable
    (by norm_num)
  rw [← D.fragment_log N] at hi ⊢
  have hm := hb.mono (ℱ.le _) le_rfl
  refine conditional_lower hm (event_read _ _ _ _ _) ((D.fragment_read H).mono (ℱ.le _) le_rfl)
    (read_log b) hi (integrable_const _) ?_
  exact (ae_of_ae_map hm.aemeasurable (D.gain_given_info q ht hg hB)).mono
    fun w hw h => hw (he w h)
end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.note_read
#print axioms StableHeat.Restart.Zoom.event_read
#print axioms StableHeat.Restart.Zoom.event_bound

