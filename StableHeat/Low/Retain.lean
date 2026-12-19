import StableHeat.Jump.Bias

/-! Retained and same-sign parts of the low-average spatial integral.
The spatial truncation is measurable jointly in heat time and the site. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a h x b z d : ℝ} {f g : ℝ → ℝ}

def retain (h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) : Prop :=
  |D h x f g| < A h x f g/2 ∨ D h x f g*(f y-g y) ≤ 0

namespace Tune
variable (q : Tune)
open scoped Classical in
def kept (a h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  if retain h x f g y then q.scalar a h x f g y else 0

def R (a h x : ℝ) (f g : ℝ → ℝ) :=
  below q.B (A h x f g) (∫ y, q.kept a h x f g y)
def Rₛ {Ω : Type*} (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.R a h w.1 (localDensity u w) (localDensity v w)

lemma mkept {T : Type*} [MeasurableSpace T] {f g : T → ℝ → ℝ} {x h y : T → ℝ}
    (a) (hh : Measurable h) (hx : Measurable x) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hy : Measurable y) :
    Measurable (fun t => q.kept a (h t) (x t) (f t) (g t) (y t)) := by
  have hd := (mav hf hx hh).sub (mav hg hx hh)
  have ha := (mav hf hx hh).add (mav hg hx hh)
  exact Measurable.ite ((measurableSet_lt (continuous_abs.measurable.comp hd)
    (ha.div_const 2)).union (measurableSet_le
      (hd.mul ((hf.sub hg).comp (measurable_id'.prodMk hy))) measurable_const))
    (q.mscalar a hh hx hf hg hy) measurable_const

lemma mRₛ {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {u v : Density Ω}
    {T : Type*} [MeasurableSpace T] {h : T → ℝ} {s : T → Site Ω}
    (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun r => q.Rₛ a (h r) u v (s r)) :=
  Measurable.ite (measurableSet_le (mA hu hv hs hh) measurable_const)
    (q.mkept a (hh.comp measurable_fst) (hs.fst.comp measurable_fst)
      (mlift (Geometric.mdensity hu hs.snd.fst hs.snd.snd))
      (mlift (Geometric.mdensity hv hs.snd.fst hs.snd.snd)) measurable_snd
      ).stronglyMeasurable.integral_prod_right'.measurable measurable_const

lemma kept_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    0 ≤ q.kept a h x f g y := by
  unfold kept; split
  · exact q.scalar_nn _ hh hf hg x y
  · exact le_rfl

lemma R_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    0 ≤ q.R a h x f g :=
  below_nn _ _ (integral_nonneg (q.kept_nn _ hh hf hg x))

lemma kept_budget (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget volume (q.kept a h x f g)
      (q.σ (A h x f g)^(1-a) * (Both.cap a*heatPow a h*A h x f g)) := by
  refine (q.scalar_bound ha hh hf hg x).mono
    (q.mkept a measurable_const measurable_const (Geometric.mconst hf.meas)
      (Geometric.mconst hg.meas) measurable_id')
    (ae_of_all _ (q.kept_nn _ hh hf hg x)) (ae_of_all _ fun y => ?_)
  unfold kept; split
  · exact le_rfl
  · exact q.scalar_nn _ hh hf hg _ _

lemma R_crude (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.R a h x f g ≤ Both.cap a*heatPow a h*(2*q.L)^(a-1)*low (2-a) q.B (A h x f g) := by
  have hc := Both.cap_pos a
  have ht := heatPow_pos a hh
  have hl := q.L_pos
  rw [R,below]
  split
  next hA =>
    refine (q.kept_budget ha.1 hh hf hg x).le.trans ?_
    rw [mul_left_comm,mul_assoc (Both.cap a*heatPow a h),low_eq (sub_pos.mpr ha.2)
      (A_nn hh hf.nn hg.nn x) hA]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hc ht).le
    rcases (A_nn hh hf.nn hg.nn x).eq_or_lt with he|hp
    · rw [← he,mul_zero]; positivity
    exact q.width_small ha hp hA
  next => exact mul_nonneg (by positivity) (low_nn _ _ _)

end Tune
end StableHeat.Jump
