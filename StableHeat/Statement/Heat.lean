import StableHeat.Heat.Solve

/-!
# Equation (absorption) with initial measure L δ₀

The statement below uses only real variables, Lebesgue integrals and the
explicit heat kernel. It does not impose any bound by a free evolution.
The proof also checks finiteness of both integrals at every positive time.
-/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Function
variable {a L s t : ℝ} {v w : ℝ → ℝ → ℝ}

/-- The one-dimensional heat kernel at a positive time. -/
def kernel (t x : ℝ) : ℝ := (√(2*π*t))⁻¹ * exp (-(x^2)/(2*t))

def PointSource (a L : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  Measurable (uncurry v) ∧
  (∀ t > 0, ∀ x, 0 ≤ v t x) ∧
  ∀ t > 0, ∀ x, v t x = L * kernel t x -
    ∫ s in Ioo 0 t, ∫ y, kernel (t-s) (x-y) * v s y ^ a

open Heat

lemma kernel_eq (t x : ℝ) : kernel t x = K t x := by
  rw [kernel,K,Form.Z,sqrt_mul (show 0 ≤ 2*π from by positivity)]
  ring

lemma kernel_sub (t x y : ℝ) : kernel t (x-y) = K t (y-x) := by
  rw [kernel_eq,← neg_sub y x,K_even t]

lemma inner_eq (hm : Measurable (uncurry v)) (hst : s < t) (x : ℝ) :
    (∫ y, kernel (t-s) (x-y) * v s y ^ a) = -back (reaction a v) t x s := by
  have hr : Measurable (uncurry (reaction a v)) := (hm.pow_const a).neg
  rw [back, P_density (slice hr s) (sub_pos.mpr hst)]
  simp only [kernel_sub,reaction,mul_neg,integral_neg,neg_neg]

theorem pointSource_iff : PointSource a L v ↔ Mild a (point L) v := by
  have he (hm : Measurable (uncurry v)) (t x : ℝ) :
      L * kernel t x - (∫ s in Ioo 0 t, ∫ y, kernel (t-s) (x-y) * v s y ^ a) =
        point L t x + J (reaction a v) t x := by
    rw [point,kernel_eq,J,integral_Ioc_eq_integral_Ioo,sub_eq_add_neg,← integral_neg]
    refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
    intro s hs
    simp only [inner_eq (a := a) hm hs.2 x,neg_neg]
  constructor
  · rintro ⟨hm,hn,h⟩
    exact ⟨hm,hn,fun t ht x => (h t ht x).trans (he hm t x)⟩
  · intro h
    exact ⟨h.meas,h.nn,fun t ht x => (h.eqn t ht x).trans (he h.meas t x).symm⟩

theorem pointSource_exists (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) :
    PointSource a L (measureV a (ENNReal.ofReal L • Measure.dirac (0:ℝ))) := by
  rw [measureV_point a hL]
  exact pointSource_iff.mpr (point_mild ha hL)

theorem PointSource.unique (hv : PointSource a L v) (hw : PointSource a L w)
    (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) : v t = w t :=
  Heat.unique ha (Free.of_point hL) (pointSource_iff.mp hv) (pointSource_iff.mp hw) ht

theorem PointSource.integrable (hv : PointSource a L v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x : ℝ) :
    (∀ s ∈ Ioo 0 t, Integrable (fun y => kernel (t-s) (x-y) * v s y ^ a)) ∧
    IntegrableOn (fun s => ∫ y, kernel (t-s) (x-y) * v s y ^ a) (Ioo 0 t) := by
  obtain ⟨c,hc⟩ := exists_cap ha (Free.of_point hL)
  have h := hc.negative (pointSource_iff.mp hv).within
  constructor
  · intro s hs
    obtain ⟨C,hC⟩ := (h.bb hc.free hs.1).bound
    simp only [kernel_sub]
    apply (K_integrable (sub_pos.mpr hs.2) x).mul_bdd (c := C)
      ((slice hv.1 s).pow_const a).aestronglyMeasurable
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs,reaction,abs_neg] using hC y
  · have hb := (h.back_integrable hc.free (k_rate hc.pos) ht x).mono_set Ioo_subset_Ioc_self
    apply hb.neg.congr_fun _ measurableSet_Ioo
    intro s hs
    exact (inner_eq hv.1 hs.2 x).symm

end StableHeat.Statement
