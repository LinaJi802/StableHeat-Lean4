import checks.InteriorTime

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
variable (H : Input a L f)
include H

omit H in
lemma reset_exact (hs : s < t) (u : SpaceTime) : resetTime s u (t-s) = u t := by
  rw [resetTime,max_eq_left (sub_nonneg.mpr hs.le),sub_add_cancel]

theorem Input.B_classical (hL : 0 < L) :
    Pointwise (B a L f) (variation a L f) := by
  refine ⟨fun _ ht => H.B_cont hL ht,?_,?_,?_⟩
  · intro t ht x
    obtain ⟨g,hg⟩ := H.B_start hL ht
    exact (hg.dx x).differentiableAt
  · intro t ht x
    have hs := half_pos ht
    have he := half_lt_self ht
    obtain ⟨g,hg⟩ := H.smoothStart hL hs
    obtain ⟨G,hG⟩ := H.source_gradient hL hs
    have hp := sub_pos.mpr he
    have hd := (hg.second hG hp x).differentiableAt
    rw [← show deriv (resetTime (t/2) (B a L f) (t-t/2)) =
      spatialSlope g (sourceAt (t/2) a L f) (t-t/2) from
        funext fun z => (hg.dx.dx _ z).deriv,reset_exact he] at hd
    exact hd
  intro t ht x
  have hs := half_pos ht
  have he := half_lt_self ht
  obtain ⟨g,hg⟩ := H.smoothStart hL hs
  obtain ⟨G,hG⟩ := H.source_gradient hL hs
  have hd := (hg.positive_time hG (sub_pos.mpr he) x).comp t
    ((hasDerivAt_id' t).sub_const (t/2))
  rw [mul_one,sourceAt,linearSource,reset_exact he,reset_exact he,sub_eq_add_neg] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds he] with r hr
  exact congrFun (reset_exact hr (B a L f)).symm x

theorem Input.B_equation (hL : 0 < L) (ht : 0 < t) (x) :
    deriv (fun r => B a L f r x) t = 1/2 * deriv (deriv (B a L f t)) x -
      a * Y a L f t x ^ (a-1) * B a L f t x ∧
    B a L f t x ∈ Icc 0 (K t x) :=
  ⟨((H.B_classical hL).dt t ht x).deriv,H.B_bounds ht _⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.B_classical
#print axioms StableHeat.Mix.Input.B_equation

