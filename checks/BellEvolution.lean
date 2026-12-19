import checks.BellHeat

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


def bellImage (a h t x y s : ℝ) :=
  bellWeight a (h+s) * Heat.K (t+2*h+s) (y-x)

lemma bell_image (hr : 0 < h+s) (ht : s ≤ t) (a x y) :
    bellImage a h t x y s = Heat.P (t-s) (zoom a (h+s) x bell) y := by
  rw [bell_back hr (sub_nonneg.mpr ht),bellImage]
  ring_nf

lemma bell_image_deriv (hr : 0 < h+s) (ht : s < t) (a x y) :
    HasDerivAt (bellImage a h t x y) (-(Heat.P (t-s) (transported a (h+s) x bell) y)) s := by
  have hv := smooth_zoom bell_smooth hr a x
  have hk := hv.heat_deriv (sub_pos.mpr ht) y
  have ha := bell_weight_pos hr a
  let w := fun u => t-s+(u-s)
  have hd : HasDerivAt w 1 s := ((hasDerivAt_id' s).sub_const s).const_add _
  have hw : w s = t-s := by simp [w]
  rw [← hw] at hk
  have h₁ := (bell_weight_deriv hr a).comp s ((hasDerivAt_id' s).const_add h)
  have h₂ := ((h₁.div_const (bellWeight a (h+s))).mul (hk.comp s hd))
  apply HasDerivAt.congr_of_eventuallyEq (h₂.congr_deriv ?_)
  · have ht' : 0 < w s := hw.symm ▸ sub_pos.mpr ht
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds ht')] with u hu
    change bellImage a h t x y u =
      bellWeight a (h+u)/bellWeight a (h+s) * Heat.P (w u) (zoom a (h+s) x bell) y
    rw [bell_back hr (le_of_lt hu),bellImage,show w u+2*(h+s) = t+2*h+u by unfold w; ring]
    field_simp
  dsimp only [Function.comp_apply]
  rw [hw,bell_transport hr,P_sub (hv.bb.scale _) (hv.lap_bb.scale _),P_scale,P_scale]
  field_simp
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bell_image
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_image_deriv

