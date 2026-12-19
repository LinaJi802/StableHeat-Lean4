import StableHeat.Dynkin.Mild
import StableHeat.Jet.Identity

/-! A common small/large jump majorant for any bounded collection of
heat tests. Its full product integral is finite by the first moment. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Set Real Filter Topology MeasureTheory Heat Poisson Dynkin
variable {a s t B x : ℝ}

lemma cost_κ (hx : 0 ≤ x) : Jet.cost x ≤ 16*κ x := by
  rcases le_total 2 x with h|h
  · refine (Jet.cost_le hx).trans ?_
    unfold κ; linarith [exp_pos (-x)]
  have he := add_one_le_exp (x/2)
  have hu : (x/2+1)*exp (-(x/2)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]; exact he
  have hv : 0 ≤ 1-exp (-(x/2)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hh : x ≤ 4*(1-exp (-(x/2))) := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr h) hv]
  have ht := pow_le_pow_left₀ hx hh 2
  have hk := κ_nn (x/2)
  refine (Jet.cost_sq hx).trans ?_
  unfold κ at *
  rw [show -x = -(x/2) + -(x/2) by ring,exp_add]
  linarith only [ht,hk]

lemma κ_int (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) :
    Integrable (fun z => κ (x*z)) (nu a) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  · apply Integrable.of_integral_ne_zero
    simp only [κ,Levy.laplace ha hx.le]
    positivity

def major (a B : ℝ) (f g : ℝ → ℝ) (y : ℝ × ℝ) :=
  κ (amp a (fun _ => B) (fun _ => B) f g y.1 * y.2)

variable {f g : ℝ → ℝ}

lemma plus_const (hb : 0 ≤ B) : Plus B (fun _ => B) :=
  ⟨⟨measurable_const,fun _ => (abs_of_nonneg hb).le⟩,fun _ => hb⟩

lemma major_int (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ B) (hf : Slice f) (hg : Slice g) :
    Integrable (major a B f g) (volume.prod (nu a)) ∧
    (∫ z, |major a B f g z| ∂volume.prod (nu a)) ≤ factor a B * (total f+total g) := by
  let h := amp a (fun _ => B) (fun _ => B) f g
  have hn (y) : 0 ≤ h y := amp_nn a (plus_const hb) (plus_const hb) hf.nn hg.nn y
  have hm : Measurable h := (measurable_const.mul (hf.meas.pow_const (1/a))).add
    (measurable_const.mul (hg.meas.pow_const (1/a)))
  have hj : Measurable (major a B f g) :=
    (show Continuous κ by unfold κ; fun_prop).measurable.comp
      ((hm.comp measurable_fst).mul measurable_snd)
  have he (y) : (∫ z, ‖major a B f g (y,z)‖ ∂nu a) = h y^a := by
    simp only [Real.norm_eq_abs,major,abs_of_nonneg (κ_nn _)]
    exact Levy.laplace ha (hn y)
  have hi : Integrable (major a B f g) (volume.prod (nu a)) := by
    rw [integrable_prod_iff hj.aestronglyMeasurable]
    constructor
    · filter_upwards with y
      change Integrable (fun z => κ (h y * z)) (nu a)
      exact κ_int (x := h y) ha (hn y)
    simp only [he]
    refine ((hf.int.add hg.int).const_mul (factor a B)).mono'
      (hm.pow_const a).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact amp_bound (zero_lt_one.trans ha.1) (plus_const hb) (plus_const hb) hf.nn hg.nn y
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.abs]
  simp only [← Real.norm_eq_abs,he]
  exact (le_abs_self _).trans (energy_bound (zero_lt_one.trans ha.1)
    (plus_const hb) (plus_const hb) hf hg)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ}
  {X Y : Path Ω} {μ η : State} {u v : Density Ω}

abbrev Point (Ω : Type*) := (Ω × ℝ) × ℝ × ℝ
def marks (P : Measure Ω) (a s t : ℝ) : Measure (Point Ω) := (clock P s t).prod (volume.prod (nu a))
instance : SigmaFinite (marks P a s t) := by unfold marks; infer_instance

def envelope (a B : ℝ) (u v : Density Ω) (p : Point Ω) :=
  major a B (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2

theorem envelope_int (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ B) (hs : 0 ≤ s) :
    Integrable (envelope a B u v) (marks P a s t) := by
  have hev (u : Density Ω) (hu : Predictable ℱ u) :
      Measurable (fun p : Point Ω => B * root a (u p.1.2 p.1.1 p.2.1)) :=
    measurable_const.mul (((uncurried hu).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).pow_const (1/a))
  have hm : Measurable (envelope a B u v) :=
    (show Continuous κ by unfold κ; fun_prop).measurable.comp
      (((hev u hx.predictable).add (hev v hy.predictable)).mul (measurable_snd.comp measurable_snd))
  rw [marks,integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    exact (major_int ha hb hu.slice hv.slice).1
  · refine ((totals_int_segment hx hy hs).const_mul (factor a B)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [hx.slices hs,hy.slices hs] with w hu hv
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs]
    exact (major_int ha hb hu.slice hv.slice).2

end StableHeat.SPDE.Ito
