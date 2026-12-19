import checks.ZoomSlab

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Counting
variable {f : Mark → ℝ} {ν : Measure Mark}

def filtration (ℱ : Filtration ℝ m) : Filtration ℝ m where
  seq t := ℱ (D.clock t)
  mono' _ _ h := ℱ.mono (D.mono.monotone h)
  le' _ := ℱ.le _

lemma usual (hu : ℱ.IsRightContinuous) : (D.filtration ℱ).IsRightContinuous := by
  refine ⟨fun t => le_trans ?_ (hu.RC (D.clock t))⟩
  rw [Filtration.rightCont_eq,Filtration.rightCont_eq]
  refine le_iInf fun r => le_iInf fun hr => ?_
  have he : t < D.elapsed r := by rw [←D.mono.lt_iff_lt,D.clock_elapsed]; exact hr
  refine iInf_le_of_le (D.elapsed r) (iInf_le_of_le he ?_)
  change ℱ (D.clock (D.elapsed r)) ≤ _
  rw [D.clock_elapsed]

lemma positive (hv : ∀ᵐ p ∂ν, 0 < p.1 ∧ 0 < p.2.2) :
    ∀ᵐ p ∂D.reduce ν, 0 < p.1 ∧ 0 < p.2.2 := by
  refine (ae_map_iff D.msmall.aemeasurable ?_).mpr ?_
  · exact (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (β := ℝ × ℝ))).inter
      (measurableSet_lt (measurable_const (a := (0:ℝ)))
        (show Measurable (fun p : Mark => p.2.2) from measurable_snd.snd))
  filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem (after_meas D.S)] with p hp ht
  exact ⟨div_pos (sub_pos.mpr ht) D.hh,div_pos hp.2 D.jump_pos⟩

lemma raw_eq (N : Noise a P ℱ) (hs : 0 ≤ s) (hf : Slab a s t f) :
    raw (D.reduce ∘ N.N) f = raw N.N (f ∘ D.small) :=
  funext fun w => D.read_reduce (N.N w) hf.meas (D.earlier hs hf)

lemma intensity_eq (hm : Measurable f) (he : ∀ p ∉ after D.S, f (D.small p) = 0) :
    (∫ p, f p ∂intensity a) = ∫ p, f (D.small p) ∂intensity a := by
  have h := D.read_reduce (intensity a) hm he
  rw [reduce,D.map_small] at h
  exact h

def noise (N : Noise a P ℱ) : Noise a P (D.filtration ℱ) where
  N := D.reduce ∘ N.N
  usual := D.usual N.usual
  complete := ⟨fun _ h t => N.complete.measurableSet_of_null h (D.clock t)⟩
  support := N.support.mono fun _ h => D.positive h
  adapted := by
    intro s t f hs ht hf
    rw [D.raw_eq N hs hf]
    exact N.adapted (D.clock_nn hs) (D.mono.monotone ht) (D.small_slab hs hf)
  finite := by
    intro s t f hs ht hf
    filter_upwards [N.finite (D.clock_nn hs) (D.mono.monotone ht) (D.small_slab hs hf)] with w hw
    exact (integrable_map_measure hf.meas.aestronglyMeasurable D.msmall.aemeasurable).mpr
      (hw.mono_measure Measure.restrict_le_self)
  mean := by
    intro s t f hs ht hf A hA
    rw [D.raw_eq N hs hf,D.intensity_eq hf.meas (D.earlier hs hf)]
    exact N.mean (D.clock_nn hs) (D.mono.monotone ht) (D.small_slab hs hf) A hA
  law := by
    intro s t f hs ht hf A hA
    rw [D.raw_eq N hs hf,D.intensity_eq (f := fun p => exp (-f p)-1)
      (hf.meas.neg.exp.sub measurable_const) (fun p hp => by simp [D.earlier hs hf p hp])]
    exact N.law (D.clock_nn hs) (D.mono.monotone ht) (D.small_slab hs hf) A hA

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.usual
#print axioms StableHeat.Restart.Zoom.positive
#print axioms StableHeat.Restart.Zoom.raw_eq
#print axioms StableHeat.Restart.Zoom.intensity_eq
#print axioms StableHeat.Restart.Zoom.noise

