import checks.RecordCompletion

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}

/-- Random starting states are allowed until the record has been conditioned. -/
structure Input (P : Measure Ω) (ℱ : Filtration ℝ m) (X : Path Ω)
    (u : Density Ω) (T : ℝ) : Prop where
  observed : Observed ℱ X
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X (max t 0) w)
  nonneg : ∀ t w x, 0 ≤ u t w x
  predictable : Predictable ℱ u
  represents : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), Represents T X u p

def Matches (P : Measure Ω) (j : Side) (Z : Ω → Record) (X : Path Ω) : Prop :=
  ∀ᵐ w ∂P, works (j.view (Z w)) ∧ ∀ t, j.trace t (Z w) = X (max t 0) w

theorem matches_encode (j : Side) (N : Noise a P ℱ) (X Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => (j.pick X Y : Path Ω) (max t 0) w)) :
    Matches P j (encode N X Y) (j.pick X Y) := by
  filter_upwards [hc] with w hw
  rw [j.view_encode]
  exact ⟨(recover (X := j.pick X Y) hw).1,fun t => by
    rw [Side.trace,j.view_encode,(recover (X := j.pick X Y) hw).2]⟩

theorem Matches.agrees (h : Matches P j Z X) (H : Input P ℱ X u T) :
    ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s ≤ T →
      j.field s (Z w) =ᵐ[volume] u s w := by
  filter_upwards [h,Measure.ae_ae_of_ae_prod H.represents] with w hw hd
  filter_upwards [hd,ae_restrict_of_ae (left_ae (readState_cadlag (j.view (Z w)))),
    ae_restrict_mem measurableSet_Ioi] with s hs hl hp
  intro ht
  have he : j.seen s (Z w) = X s w :=
    (j.seen_eq hw.1 s).trans ((hw.2 s).trans (congrArg (X · w) (max_eq_left (le_of_lt hp))))
  apply readField_agrees hp _ (H.predictable.space s w) (H.nonneg s w)
  · rw [he]
    exact hs ht
  rw [j.seen_eq hw.1]
  exact hl.congr' (Eventually.of_forall fun r => (j.seen_eq hw.1 r).symm)

theorem Matches.regular [IsProbabilityMeasure P] (h : Matches P j Z X)
    (hm : Measurable Z) (H : Input P ℱ X u T) : j.Regular T (P.map Z) := by
  refine ⟨(ae_map_iff hm.aemeasurable (j.mview mworks)).mpr (h.mono fun _ hw => hw.1),?_⟩
  let ν := volume.restrict (Ioi (0:ℝ))
  have hp := (show MeasurePreserving Z P (P.map Z) from ⟨hm,rfl⟩).prod (MeasurePreserving.id ν)
  have he := mrepresents (X := j.trace) T j.trace_joint j.field_pred
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable he]
  refine (Measure.ae_prod_iff_ae_ae (hp.measurable he)).mpr ?_
  filter_upwards [h.agrees H,h,Measure.ae_ae_of_ae_prod H.represents] with w hw hh hh'
  filter_upwards [hw,hh',ae_restrict_mem measurableSet_Ioi] with s hs hr hpos
  intro ht
  change (j.trace s (Z w) : Measure ℝ) = _
  rw [hh.2 s,max_eq_left (le_of_lt hpos),hr ht]
  exact withDensity_congr_ae ((hs ht).symm.mono fun _ h' => congrArg ENNReal.ofReal h')

end StableHeat.Restart

#print axioms StableHeat.Restart.matches_encode
#print axioms StableHeat.Restart.Matches.agrees
#print axioms StableHeat.Restart.Matches.regular

