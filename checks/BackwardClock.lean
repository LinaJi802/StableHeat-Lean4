import checks.MovingRate

/-! The backward scaled test has the claimed classical drift. The time
remaining r decreases at unit speed and h denotes its final value. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma zoom_second (hf : Differentiable ℝ f) (hg : Differentiable ℝ (deriv f))
    (hh : 0 < h) (a x y) :
    deriv (deriv (zoom a h x f)) y = h^(-p a)/h * lap f (coord h x y) := by
  have hc : HasDerivAt (coord h x) (1/√h) y :=
    ((hasDerivAt_id' y).sub_const x).div_const _
  have he := ((((hg _).hasDerivAt.comp y hc).mul_const (1/√h)).const_mul (h^(-p a)))
  rw [space_zoom hf]
  have hp := Real.sqrt_pos_of_pos hh
  refine he.deriv.trans ?_
  unfold lap
  field_simp
  rw [Real.sq_sqrt hh.le]

lemma power_zoom (ha : 1 < a) (hh : 0 < h) (hf : 0 ≤ f (coord h x y)) :
    zoom a h x f y ^ a = h^(-p a)/h * (f (coord h x y) ^ a) := by
  rw [zoom,mul_rpow (rpow_pos_of_pos hh _).le hf,← rpow_mul hh.le,
    show -p a*a = -p a-1 by linarith only [p_mul ha],rpow_sub_one hh.ne']

def reverseFlow (a h T x : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  zoom a h x (functionV a f ((T-s)/h-1))

lemma reverse_deriv (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hh : 0 < h) (hr : h < T-s)
    (x y) :
    let B := reverseFlow a h T x f
    HasDerivAt (fun z => B z y) ((B s y)^a - (1/2)*deriv (deriv (B s)) y) s := by
  let q := (T-s)/h-1
  have hq : 0 < q := sub_pos.mpr ((one_lt_div hh).mpr hr)
  have H := (Smoothing.absorption hf ha).2
  have hd := (((hasDerivAt_id' s).const_sub T).div_const h).sub_const 1
  have ht := ((H.dt _ hq (coord h x y)).comp s hd).const_mul (h^(-p a))
  refine ht.congr_deriv ?_
  dsimp only [reverseFlow,reaction,Function.comp_apply]
  rw [zoom_second (H.dx _ hq) (H.dxx _ hq) hh,power_zoom ha.1 hh ((hf.sol ha _).nn _)]
  unfold q
  ring

theorem moving_heat (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ)
    (hh : 0 < h) (hr : h < T-s) (x y) :
    let B := fun z => moving a b δ (log ((T-z)/h)) (T-z) x
    deriv (fun z => B z y) s + (1/2)*deriv (deriv (B s)) y = B s y ^ a := by
  have ht := reverse_deriv ha (plus_data ha hb hd) hh hr x y
  have he (z) (hz : 0 < T-z) : moving a b δ (log ((T-z)/h)) (T-z) x =
      reverseFlow a h T x (plusTest a b δ) z := moving_eq hz hh _ _ _ _
  have hc : (fun z => moving a b δ (log ((T-z)/h)) (T-z) x y) =ᶠ[𝓝 s]
      fun z => reverseFlow a h T x (plusTest a b δ) z y := by
    filter_upwards [gt_mem_nhds (show s < T by linarith)] with z hz
    exact congrFun (he z (sub_pos.mpr hz)) y
  dsimp only
  rw [hc.deriv_eq,he s (hh.trans hr),ht.deriv,sub_add_cancel]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.reverse_deriv
#print axioms StableHeat.Growth.Sampling.moving_heat
