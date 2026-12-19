import checks.SmoothStart

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable {U V : SpaceTime}

structure SpatialDerivative (u U : SpaceTime) : Prop where
  dx : ∀ t x, HasDerivAt (u t) (U t x) x
  bound : Controlled U
  time : ∀ x, Continuous (fun t => U t x)

def spatialSlope (g : ℝ → ℝ) (F : SpaceTime) (t x : ℝ) := P t g x - gradJ F t x

lemma SmoothStart.dx (h : SmoothStart v F g) :
    SpatialDerivative v (spatialSlope g F) := by
  have hd := h.start.slope
  have hc := control h.forcing
  refine ⟨fun t x => ?_,?_,fun x => (P_time hd h.start.cont x).sub
    (hc.grad_time h.forcing.time x)⟩
  · rw [h.formula t]
    exact (heat_follow h.start.data.toBB hd h.start.dx t x).sub (hc.J_gradient t x)
  obtain ⟨B,hb⟩ := hd.bound
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨(param_P (F := fun _ => g) measurable_fst measurable_snd
    (hd.meas.comp measurable_snd)).sub hc.gradJ_meas,?_⟩
  intro T hT
  obtain ⟨C,hC,hc'⟩ := hc.gradJ_bound hT
  exact ⟨B+C,add_nonneg hB hC,fun t ht x =>
    (abs_sub _ _).trans (add_le_add (P_bound hb t x) (hc' t ht x))⟩

lemma Input.shift_gradient (H : Input a L f) (hs : 0 < s) :
    ∃ U, SpatialDerivative (resetTime s (Y a L f)) U := by
  obtain ⟨g,hg⟩ := H.Y_start hs
  rw [H.resetY hs]
  exact ⟨_,hg.first H.ha,hg.slope_control H.ha,hg.slope_time H.ha⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.SmoothStart.dx
#print axioms StableHeat.Mix.Input.shift_gradient

