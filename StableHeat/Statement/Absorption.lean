import StableHeat.Statement.Heat
import StableHeat.Heat.Data

/-! The nonlinear semigroup for general Borel or finite measure data.
All heat kernels are displayed in Lebesgue coordinates. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Function Heat
variable {a L s t : ℝ} {u v w Q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

def BorelData (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ x, 0 ≤ f x ∧ f x ≤ C

def diffuse (f : ℝ → ℝ) (t x : ℝ) :=
  if 0 < t then (∫ y, kernel t (x-y) * f y) else f x

def diffuseMeasure (μ : Measure ℝ) (t x : ℝ) := ∫ y, kernel t (x-y) ∂μ

/-- The two arguments after the parameter are the free heat evolution
and its nonlinear counterpart. No comparison or growth bound is assumed. -/
def Absorbs (a : ℝ) (Q v : ℝ → ℝ → ℝ) : Prop :=
  Measurable (uncurry v) ∧
  (∀ t > 0, ∀ x, 0 ≤ v t x) ∧
  ∀ t > 0, ∀ x, v t x = Q t x -
    ∫ s in Ioo 0 t, ∫ y, kernel (t-s) (x-y) * v s y ^ a

theorem borel_iff : BorelData f ↔ Data f := by
  constructor
  · rintro ⟨hm,C,hC⟩
    exact ⟨BB.of_nonneg hm (fun x => (hC x).1) (fun x => (hC x).2),fun x => (hC x).1⟩
  · intro h
    obtain ⟨C,hC⟩ := h.bound
    exact ⟨h.meas,C,fun x => ⟨h.nn x,(le_abs_self _).trans (hC x)⟩⟩

theorem diffuse_eq (hf : Measurable f) : diffuse f = datum f := by
  ext t x
  by_cases ht : 0 < t
  · rw [diffuse,ite_eq_left ht,datum,P_density hf ht]
    simp only [kernel_sub]
  · rw [diffuse,ite_eq_right ht,datum,P_nonpos (not_lt.mp ht)]

theorem diffuseMeasure_eq (μ : Measure ℝ) : diffuseMeasure μ = convolution μ := by
  ext t x
  simp only [diffuseMeasure,kernel_eq,convolution]

theorem absorbs_iff : Absorbs a Q v ↔ Mild a Q v := by
  have he (hm : Measurable (uncurry v)) (t x : ℝ) :
      Q t x - (∫ s in Ioo 0 t, ∫ y, kernel (t-s) (x-y) * v s y ^ a) =
        Q t x + J (reaction a v) t x := by
    rw [J,integral_Ioc_eq_integral_Ioo,sub_eq_add_neg,← integral_neg]
    refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
    intro s hs
    simp only [inner_eq (a := a) hm hs.2 x,neg_neg]
  constructor
  · rintro ⟨hm,hn,h⟩
    exact ⟨hm,hn,fun t ht x => (h t ht x).trans (he hm t x)⟩
  · intro h
    exact ⟨h.meas,h.nn,fun t ht x => (h.eqn t ht x).trans (he h.meas t x).symm⟩

def FiniteIntegrals (a : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x,
    (∀ s ∈ Ioo 0 t, Integrable (fun y => kernel (t-s) (x-y) * v s y ^ a)) ∧
    IntegrableOn (fun s => ∫ y, kernel (t-s) (x-y) * v s y ^ a) (Ioo 0 t)

theorem Absorbs.integrable (hv : Absorbs a Q v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) : FiniteIntegrals a v := by
  obtain ⟨c,hc⟩ := exists_cap ha hQ
  have h := hc.negative (absorbs_iff.mp hv).within
  intro t ht x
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

theorem absorption_measure (ha : a ∈ Ioo (1:ℝ) 2) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Absorbs a (diffuseMeasure μ) (measureV a μ) ∧ FiniteIntegrals a (measureV a μ) ∧
      ∀ v, Absorbs a (diffuseMeasure μ) v → ∀ t > 0, v t = measureV a μ t := by
  rw [diffuseMeasure_eq]
  have hQ := Free.of_measure μ
  have h := V_mild ha hQ
  exact ⟨absorbs_iff.mpr h,(absorbs_iff.mpr h).integrable ha hQ,
    fun _ hv _ ht => Heat.unique ha hQ (absorbs_iff.mp hv) h ht⟩

theorem absorption_function (ha : a ∈ Ioo (1:ℝ) 2) (hf : BorelData f) :
    functionV a f 0 = f ∧ Absorbs a (diffuse f) (functionV a f) ∧
    FiniteIntegrals a (functionV a f) ∧
    ∀ v, v 0 = f → Absorbs a (diffuse f) v → ∀ t ≥ 0, v t = functionV a f t := by
  rw [diffuse_eq hf.1]
  have hd := borel_iff.mp hf
  have hQ := Free.of_function hd.toBB hd.nn
  have h := hd.mild ha
  refine ⟨functionV_zero a f,absorbs_iff.mpr h,(absorbs_iff.mpr h).integrable ha hQ,?_⟩
  intro v he hv t ht
  rcases ht.eq_or_lt with h₀ | hp
  · rw [← h₀,he,functionV_zero]
  exact Heat.unique ha hQ (absorbs_iff.mp hv) h hp

end StableHeat.Statement
