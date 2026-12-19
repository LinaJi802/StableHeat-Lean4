import StableHeat.Solution

/-! A bounded signed test of the terminal martingale increment and its conditional expectations. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

def signed (P : Measure Ω) (A : Set Ω) (f : Ω → ℝ) :=
  (∫ w in A, f w ∂P) - ∫ w in Aᶜ, f w ∂P

lemma test_bound (hA : MeasurableSet A) (h : Integrable f P) :
    |signed P A f| ≤ ∫ w, |f w| ∂P := by
  refine (abs_sub _ _).trans ?_
  rw [← integral_add_compl hA h.abs]
  exact add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs

lemma test_abs (hm : Measurable f) (h : Integrable f P) :
    signed P {w | 0 ≤ f w} f = ∫ w, |f w| ∂P := by
  have ha := measurableSet_le (measurable_const (a := (0:ℝ))) hm
  rw [signed,← integral_add_compl ha h.abs,sub_eq_add_neg,← integral_neg]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun ha fun w hw => (abs_of_nonneg hw).symm)
    (setIntegral_congr_fun ha.compl fun w hw => (abs_of_neg (not_le.mp hw)).symm)

abbrev band := Ioc (1:ℝ) 3
abbrev time := volume.restrict band
def total (Z : ℝ → Ω → ℝ) (w : Ω) : ℝ := ∫ r, Z r w ∂time

structure Fair (P : Measure Ω) (ℱ : Filtration ℝ m) (Z : ℝ → Ω → ℝ) : Prop where
  adapted : ∀ t ≥ 0, Measurable[ℱ t] (Z t)
  int : ∀ t ≥ 0, Integrable (Z t) P
  prod : Integrable (uncurry Z) (time.prod P)
  balance : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {A}, MeasurableSet[ℱ s] A →
    (∫ w in A, Z t w ∂P) = ∫ w in A, Z s w ∂P

namespace Fair
variable [IsProbabilityMeasure P] (h : Fair P ℱ Z)
include h

omit [IsProbabilityMeasure P] in
lemma sub (k : Fair P ℱ W) : Fair P ℱ (fun t w => Z t w - W t w) := by
  refine ⟨fun t ht => (h.adapted t ht).sub (k.adapted t ht),
    fun t ht => (h.int t ht).sub (k.int t ht),h.prod.sub k.prod,?_⟩
  intro s t hs ht B hB
  rw [integral_sub (h.int t (hs.trans ht)).integrableOn (k.int t (hs.trans ht)).integrableOn,
    integral_sub (h.int s hs).integrableOn (k.int s hs).integrableOn,
    h.balance hs ht hB,k.balance hs ht hB]

omit [IsProbabilityMeasure P] in
lemma past (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[ℱ s] A) :
    signed P A (Z t) = signed P A (Z s) :=
  congrArg₂ (· - ·) (h.balance hs ht hA) (h.balance hs ht hA.compl)

omit [IsProbabilityMeasure P] in
lemma abs_mono (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ w, |Z s w| ∂P) ≤ ∫ w, |Z t w| ∂P := by
  have hm := h.adapted s hs
  have hA := measurableSet_le (measurable_const (a := (0:ℝ))) hm
  rw [← test_abs (hm.mono (ℱ.le _) le_rfl) (h.int s hs),← h.past hs ht hA]
  exact (le_abs_self _).trans (test_bound (ℱ.le _ _ hA) (h.int _ (hs.trans ht)))

lemma prod_on (A : Set Ω) : Integrable (uncurry Z) (time.prod (P.restrict A)) :=
  h.prod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

lemma signed_int (A : Set Ω) : Integrable (fun t => signed P A (Z t)) time :=
  (h.prod_on A).integral_prod_left.sub (h.prod_on Aᶜ).integral_prod_left

lemma swap (A : Set Ω) : (∫ r, signed P A (Z r) ∂time) = signed P A (total Z) := by
  exact (integral_sub (h.prod_on A).integral_prod_left (h.prod_on Aᶜ).integral_prod_left).trans
    (congrArg₂ (· - ·) (integral_integral_swap (h.prod_on A))
      (integral_integral_swap (h.prod_on Aᶜ)))

end Fair

end StableHeat.Area

