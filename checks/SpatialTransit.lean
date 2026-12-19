import checks.ProfileTransit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {f g e d : Surface} {b c h x : ℝ}

theorem guard_transit (ha : a ∈ Ioo (1:ℝ) 2) (ht : T < t) (x : ℝ) (hc : 0 ≤ C) :
    Transit T (slide a t x (guardTest a C)) (slideOp a t x (guardTest a C)) := by
  have h := (bell_transit ha.1 ht x).blend (profile_transit ha ht x) zero_le_one hc
  convert h using 1
  · ext r y
    simp only [blend,slide,zoom,guardTest]
    ring
  ext r y
  simp only [blend,slideOp,transported,zoom,guard_move ha]
  ring

theorem spatial_transit (ha : a ∈ Ioo (1:ℝ) 2) (ht : T < t) (x : ℝ) (hc : 0 ≤ C) :
    Transit T (slide a t x (carrier a (spatial a C)))
      (slideOp a t x (carrier a (spatial a C))) := by
  rw [carrier_spatial ha]
  have h := bell_transit ha.1 ht x
  have hm (z) : Sampling.move a bell z = (p a-1/4-z^2/8)*bell z := by
    simpa using bell_move a 1 z
  convert h.blend h hc (le_refl (0:ℝ)) using 1
  · ext r y
    simp only [blend,slide,zoom]
    ring
  ext r y
  simp only [blend,slideOp,transported,zoom,bell_move,hm]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.guard_transit
#print axioms StableHeat.Growth.Sampling.Quadratic.spatial_transit

