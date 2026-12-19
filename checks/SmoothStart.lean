import checks.ResetSource

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)

lemma smooth_start (hf : BB f) (hs : 0 < s) (hF : Field F)
    (he : g = fun x => P s f x - J F s x) (hn : Data g) :
    ∃ d, RegularStart g d := by
  have hc := control hF
  obtain ⟨B,hb⟩ := hf.bound
  obtain ⟨C,_,hC⟩ := hc.gradJ_bound hs
  have hd := heat_gradient hf hs
  have hm := hd.2.sub (hc.grad_space s)
  refine ⟨fun x => gradient s f x - gradJ F s x,hn,⟨hm.measurable,weightBound B s+C,fun x =>
    (abs_sub _ _).trans (add_le_add (gradient_bound hb _ _) (hC _ le_rfl x))⟩,?_,hm⟩
  intro x
  rw [he]
  exact (hd.1 _).sub (hc.J_gradient _ _)

lemma Input.B_start (H : Input a L f) (hL : 0 < L) (hs : 0 < s) :
    ∃ g, RegularStart (B a L f s) g := by
  have hp := half_pos hs
  have hh := H.resetB_form hp (s/2)
  rw [resetTime,max_eq_left hp.le,add_halves] at hh
  exact smooth_start (H.B_trajectory.bb _ hp) hp (H.sourceAt_field hL hp) hh
    ⟨H.B_trajectory.bb _ hs,fun x => (H.B_bounds hs x).1⟩

structure SmoothStart (v F : SpaceTime) (g : ℝ → ℝ) : Prop where
  field : Field v
  forcing : Field F
  start : RegularStart (v 0) g
  formula : ∀ t, v t = fun x => P t (v 0) x - J F t x

lemma SmoothStart.duhamel (h : SmoothStart v F g) : SPDE.Duhamel v F :=
  fun t _ x => congrFun (h.formula t) x

lemma Input.smoothStart (H : Input a L f) (hL : 0 < L) (hs : 0 < s) :
    ∃ g, SmoothStart (resetTime s (B a L f)) (sourceAt s a L f) g := by
  obtain ⟨g,hg⟩ := H.B_start hL hs
  refine ⟨g,H.resetB_field hL hs,H.sourceAt_field hL hs,?_,fun t => ?_⟩
  · rwa [resetTime_zero]
  rw [resetTime_zero]
  exact H.resetB_form hs t

end StableHeat.Mix

#print axioms StableHeat.Mix.smooth_start
#print axioms StableHeat.Mix.Input.B_start
#print axioms StableHeat.Mix.Input.smoothStart

