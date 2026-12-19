import checks.SmoothBell

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


def bellWeight (a r : ℝ) := r^(-p a) * √(2*r) / Form.Z

lemma bell_as_heat (hr : 0 < r) (a x y) :
    zoom a r x bell y = bellWeight a r * Heat.K (2*r) (y-x) := by
  have hp := Form.Z_pos
  have he : -(((y-x)/√r)^2)/4 = -((y-x)^2)/(2*(2*r)) := by
    rw [div_pow,Real.sq_sqrt hr.le]
    ring
  unfold zoom coord bell bellWeight Heat.K
  rw [he]
  field_simp

lemma bell_back (hr : 0 < r) (ht : 0 ≤ t) (a x y) :
    Heat.P t (zoom a r x bell) y = bellWeight a r * Heat.K (t+2*r) (y-x) := by
  rw [show zoom a r x bell = fun z => bellWeight a r * Heat.K (2*r) (z-x)
    from funext (bell_as_heat hr a x),P_scale,P_K ht (by positivity)]

lemma bell_weight_pos (hr : 0 < r) (a : ℝ) : 0 < bellWeight a r :=
  div_pos (mul_pos (by positivity) (by positivity)) Form.Z_pos

lemma bell_weight_deriv (hr : 0 < r) (a : ℝ) :
    HasDerivAt (bellWeight a) ((1/2-p a)/r * bellWeight a r) r := by
  have hd := (hasDerivAt_id' r).rpow_const (p := -p a) (Or.inl hr.ne')
  have hs := ((hasDerivAt_id' r).const_mul 2).sqrt (by positivity)
  refine ((hd.mul hs).div_const _).congr_deriv ?_
  have hZ := Form.Z_pos
  unfold bellWeight
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ r*2)]
  ring

def transported (a r x : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  zoom a r x (Sampling.move a φ) y / r

lemma bell_transport (hr : 0 < r) (a x) :
    transported a r x bell =
      fun y => (p a-1/2)/r * zoom a r x bell y - 1/2 * lap (zoom a r x bell) y := by
  funext y
  have hb (w) : Sampling.move a bell w = (p a-1/4-w^2/8) * bell w := by
    simpa using bell_move a 1 w
  rw [transported,lap,zoom_second bell_smooth.diff bell_smooth.diff' hr,
    bell_second,zoom,zoom,hb]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bell_as_heat
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_back
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_weight_pos
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_weight_deriv
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_transport

