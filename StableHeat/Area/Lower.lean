import StableHeat.Area.Signed

/-! A martingale gap before the midpoint gives a quantitative gap for the integrated observable. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

variable [IsProbabilityMeasure P]

lemma interval_bound {g : ℝ → ℝ} (hg : Integrable g time)
    (ht : t ∈ Icc (1:ℝ) 3) (h₁ : ∀ r ∈ Ioc 1 t, -c ≤ g r)
    (h₂ : ∀ r ∈ Ioc t 3, c ≤ g r) :
    (4-2*t)*c ≤ ∫ r, g r ∂time := by
  have hi : IntegrableOn g (Ioc 1 t) := IntegrableOn.mono_set hg (Ioc_subset_Ioc_right ht.2)
  have hj : IntegrableOn g (Ioc t 3) := IntegrableOn.mono_set hg (Ioc_subset_Ioc_left ht.1)
  unfold time band
  rw [← Ioc_union_Ioc_eq_Ioc ht.1 ht.2,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hi hj]
  refine le_trans ?_ (add_le_add
    (setIntegral_mono_on (integrableOn_const (by finiteness)) hi measurableSet_Ioc h₁)
    (setIntegral_mono_on (integrableOn_const (by finiteness)) hj measurableSet_Ioc h₂))
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    Real.volume_real_Ioc,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ht.1),
    max_eq_left (sub_nonneg.mpr ht.2)]
  exact le_of_eq (by ring)

namespace Fair
variable (h : Fair P ℱ Z)
include h

theorem lower (ht : t ∈ Icc (1:ℝ) 3) :
    (4-2*t)*(∫ w, |Z t w| ∂P) ≤ ∫ w, |total Z w| ∂P := by
  have hn := zero_le_one.trans ht.1
  let A := {w | 0 ≤ Z t w}
  have hm := h.adapted t hn
  have ha : MeasurableSet[ℱ t] A := measurableSet_le measurable_const hm
  have ha' : MeasurableSet A := ℱ.le _ _ ha
  have hb := (le_abs_self _).trans (test_bound ha' h.prod.integral_prod_right)
  refine le_trans ?_ (show signed P A (total Z) ≤ _ from hb)
  rw [← h.swap]
  refine interval_bound (h.signed_int A) ht ?_ ?_
  · intro r hr
    have hp : 0 ≤ r := zero_le_one.trans hr.1.le
    exact (abs_le.mp ((test_bound ha' (h.int r hp)).trans (h.abs_mono hp hr.2))).1
  intro r hr
  rw [h.past hn hr.1.le ha]
  exact (test_abs (hm.mono (ℱ.le _) le_rfl) (h.int _ hn)).ge

theorem finish :
    (1/2:ℝ)*(∫ w, |Z (7/4) w| ∂P) ≤ ∫ w, |total Z w| ∂P := by
  simpa only [show (4:ℝ)-2*(7/4) = 1/2 by norm_num] using
    h.lower (t := 7/4) (by norm_num)

lemma total_gap (he : 0 < P.real {w | Z (7/4) w ≠ 0}) :
    0 < P.real {w | total Z w ≠ 0} := by
  have ht := h.int (7/4) (by norm_num)
  have hi : Integrable (total Z) P := h.prod.integral_prod_right
  have h₁ : 0 < ∫ w, |Z (7/4) w| ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) ht.abs]
    rw [measureReal_def,ENNReal.toReal_pos_iff] at he
    simpa only [support,abs_ne_zero] using he.1
  have h₂ := (mul_pos (by norm_num : (0:ℝ) < 1/2) h₁).trans_le h.finish
  rw [integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) hi.abs] at h₂
  rw [measureReal_def,ENNReal.toReal_pos_iff]
  refine ⟨?_,measure_lt_top _ _⟩
  simpa only [support,abs_ne_zero] using h₂

end Fair

end StableHeat.Area

