import StableHeat.Heat.Subadd

/-! Canonical solutions for measures and Borel functions, including Lemma (lem:comparison). -/
noncomputable section
namespace StableHeat.Heat
open Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a s t L : ℝ} {Q u : SpaceTime}

/-- At zero we return the specified value of Q. For measure data the equation
and the representative u are used only at strictly positive times. -/
def V (a : ℝ) (Q : SpaceTime) (t x : ℝ) :=
  if 0 < t then
    if h : ∃ u, Mild a Q u then h.choose t x else 0
  else Q 0 x

@[simp] theorem V_zero (a : ℝ) (Q : SpaceTime) : V a Q 0 = Q 0 := by ext; simp [V]

theorem V_mild (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) : Mild a Q (V a Q) := by
  have ex := existence ha hQ
  have h := ex.choose_spec
  have he (r) (hr : 0 < r) : V a Q r = ex.choose r := by ext; simp [V,hr,ex]
  refine ⟨?_,fun _ hr x => by rw [he _ hr]; exact h.nn _ hr _,?_⟩
  · have eq : Function.uncurry (V a Q) = (fun z : ℝ × ℝ =>
        if 0 < z.1 then ex.choose z.1 z.2 else Q 0 z.2) := by
      ext z
      simp [Function.uncurry,V,ex]
    rw [eq]
    exact h.meas.ite (measurableSet_lt measurable_const measurable_fst)
      ((slice hQ.meas 0).comp measurable_snd)
  intro r hr y
  rw [he _ hr,h.eqn _ hr]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  unfold back reaction
  rw [he z hz.1]

lemma V_congr (ha : a ∈ Ioo (1:ℝ) 2) {R : SpaceTime} (hQ : Free Q) (hR : Free R)
    (h : ∀ t > 0, ∀ x, Q t x = R t x) (ht : 0 < t) : V a Q t = V a R t := by
  have hu := V_mild ha hQ
  have hv := V_mild ha hR
  exact funext fun x => le_antisymm
    (monotone ha hQ hR hu hv (fun _ h' _ => (h _ h' _).le) ht x)
    (monotone ha hR hQ hv hu (fun _ h' _ => (h _ h' _).ge) ht x)

def measureV (a : ℝ) (μ : Measure ℝ) := V a (convolution μ)
def functionV (a : ℝ) (f : ℝ → ℝ) := V a (datum f)
def pointV (a L : ℝ) := V a (point L)

@[simp] theorem functionV_zero (a : ℝ) (f : ℝ → ℝ) : functionV a f 0 = f := by
  rw [functionV,V_zero,datum,P_zero]

theorem point_mild (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) :
    Mild a (point L) (pointV a L) := V_mild ha (Free.of_point hL)

lemma conv_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ht : 0 < t) (x) :
    convolution (μ+ν) t x = convolution μ t x + convolution ν t x :=
  integral_add_measure (K_input μ ht x) (K_input ν ht x)

lemma convolution_point (hL : 0 ≤ L) :
    convolution (ENNReal.ofReal L • Measure.dirac (0:ℝ)) = point L := by
  ext t x
  simp only [convolution,point,integral_smul_measure,integral_dirac,sub_zero,
    ENNReal.toReal_ofReal hL,smul_eq_mul]

theorem measureV_point (a : ℝ) (hL : 0 ≤ L) :
    measureV a (ENNReal.ofReal L • Measure.dirac (0:ℝ)) = pointV a L := by
  rw [measureV,pointV,convolution_point hL]

theorem measure_subadd (ha : a ∈ Ioo (1:ℝ) 2) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ht : 0 < t) (x) :
    0 ≤ measureV a (μ+ν) t x - measureV a μ t x ∧
    measureV a (μ+ν) t x - measureV a μ t x ≤ measureV a ν t x ∧
    measureV a ν t x ≤ convolution ν t x := by
  have hQ := Free.of_measure μ
  have hR := Free.of_measure ν
  have h := V_congr ha (Free.of_measure (μ+ν)) (hQ.add hR) (fun _ h _ => conv_add μ ν h _) ht
  unfold measureV
  rw [h]
  exact subadd ha hQ hR (V_mild ha hQ) (V_mild ha hR) (V_mild ha (hQ.add hR)) ht _

theorem measure_flow (ha : a ∈ Ioo (1:ℝ) 2) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : 0 < s) (ht : 0 < t) : functionV a (measureV a μ s) t = measureV a μ (t+s) := by
  have h := Free.of_measure μ
  have hu := V_mild ha h
  exact flow ha h hu hs (V_mild ha (Free.of_function (hu.within.bb h hs) (hu.nn _ hs))) ht

theorem function_flow (ha : a ∈ Ioo (1:ℝ) 2) {f : ℝ → ℝ} (hf : BB f) (hn : ∀ x, 0 ≤ f x)
    (hs : 0 < s) (ht : 0 < t) : functionV a (functionV a f s) t = functionV a f (t+s) := by
  have h := Free.of_function hf hn
  have hu := V_mild ha h
  exact flow ha h hu hs (V_mild ha (Free.of_function (hu.within.bb h hs) (hu.nn _ hs))) ht

theorem function_comparison (ha : a ∈ Ioo (1:ℝ) 2) {f g : ℝ → ℝ} (hf : BB f) (hg : BB g)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (ht : 0 < t) (x) :
    max (functionV a f t x - functionV a g t x) 0 ≤ P t (fun y => max (f y - g y) 0) x :=
  positive_part ha hf hg hn hm (V_mild ha (Free.of_function hf hn))
    (V_mild ha (Free.of_function hg hm)) ht x

end StableHeat.Heat
