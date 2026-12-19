import StableHeat.Aim.Space

/-! Spatial average of a positive ordered difference. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma Scene.equity (h : Scene f g) : Budget volume (fun y => f y-g y) (total f-total g) :=
  ⟨h.order.mono fun _ hw => sub_nonneg.mpr hw,h.high.int.sub h.low.int,
    (integral_sub h.high.int h.low.int).le⟩

lemma Scene.expand (h : Scene f g) (hV : BB V) :
    spread V f g = ∫ y, (f y-g y)*V y := by
  simp only [sub_mul,integral_sub (h.high.integral hV) (h.low.integral hV),spread,pair]

lemma Scene.average (H : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hc : Envelope a C)
    (hh : 0 < h) (hr : 0 < r) (v : ℝ) :
    Budget places (fun x => spread (infiniteTest a (h*r) (v+√h*x)) f g)
      (C*h^(-p a)*r^(-γ a)*(total f-total g)) := by
  let Z := fun z : ℝ × ℝ => (f z.1-g z.1)*infiniteTest a (h*r) (v+√h*z.2) z.1
  have hm : Measurable Z :=
    ((H.high.meas.sub H.low.meas).comp measurable_fst).mul
      (profile_meas ha measurable_const (by fun_prop) measurable_fst)
  have hh' := hc.1
  have he := H.equity.scale (show 0 ≤ C*h^(-p a)*r^(-γ a) by positivity)
  refine (Budget.full hm he (σ := places) ?_).project.transfer (ae_of_all _ fun x =>
    (H.expand (infinite_data ha (mul_pos hh hr) _).toBB).symm)
  filter_upwards [H.order] with y hy
  rw [mul_comm]
  exact (space_band ha hc hh hr v y).scale (sub_nonneg.mpr hy)

lemma tilt_one (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tilt δ 1 x y ≤ δ+x := by
  rw [tilt,rpow_one]
  refine (mul_le_of_le_one_left (gap_pos hd hx).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hy))).trans ?_
  unfold gap; linarith [add_one_le_exp (-x)]

lemma Scene.estimate (H : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hc : Envelope a C)
    (hh : 0 < h) (hd : 0 < δ) (hr : r ∈ Ioc (0:ℝ) 1) (v : ℝ) :
    Budget places (fun x => δ + spread (infiniteTest a (h*r) (v+√h*x)) f g)
      ((2*δ+C*h^(-p a)*(total f-total g))*r^(-γ a)) := by
  have he := (Budget.constant places hd.le).add (H.average ha hc hh hr.1 v)
  refine he.bigger ?_
  rw [places_size,add_mul,mul_right_comm (C*h^(-p a)) (total f-total g)]
  exact add_le_add_left (le_mul_of_one_le_right (by positivity)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr (gamma_pos ha).le))) _

end StableHeat.Growth
