import StableHeat.Cut.Mass
import StableHeat.Bands.Budget

/-! Scaling at a random density and the exact number and mass
compensators. Integrability is obtained along with the identities. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE.Dynkin Levy
open scoped ENNReal
variable {a d x : ℝ}

lemma rescale (ha : 0 < a) (hx : 0 ≤ x) {f : ℝ → ℝ≥0∞}
    (hm : Measurable f) (hf : f 0 = 0) :
    (∫⁻ z, f (root a x*z) ∂nu a) = ENNReal.ofReal x * ∫⁻ r, f r ∂nu a := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [root,zero_rpow (inv_pos.mpr ha).ne',hf]
  have hp : 0 < root a x := rpow_pos_of_pos hx _
  rw [Both.substitution (f := fun z => f (root a x*z)) hp (by fun_prop) a,root_pow ha hx.le]
  simp only [mul_div_cancel₀ _ hp.ne']

lemma tail_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    IntegrableOn (fun _ => (1:ℝ)) (Ioi d) (nu a) :=
  Integrable.of_integral_ne_zero ((tail ha hd).trans_ne (count_pos ha hd).ne')

lemma large_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    IntegrableOn (fun z => z) (Ioi d) (nu a) := by
  have hc := c_pos ha
  have hp := sub_pos.mpr ha.1
  exact Integrable.of_integral_ne_zero ((large ha hd).trans_ne (by positivity))

lemma single (d z : ℝ) : max (z-d) 0 = (Ioi d).indicator (fun r => r-d) z := by
  by_cases h : d < z
  · exact (max_eq_left (sub_nonneg.mpr h.le)).trans (indicator_of_mem (show z ∈ Ioi d from h) (fun r => r-d)).symm
  · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).trans (indicator_of_notMem h _).symm

lemma single_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫ z, max (z-d) 0 ∂nu a) = kill a d := by
  simp_rw [single]
  have hi : IntegrableOn (fun _ => d) (Ioi d) (nu a) := by
    simpa only [mul_one] using! (tail_int ha hd).const_mul d
  have he : (∫ _ in Ioi d, d ∂nu a) = d * (∫ _ in Ioi d, (1:ℝ) ∂nu a) := by
    rw [← integral_const_mul]; simp only [mul_one]
  have hp := sub_pos.mpr ha.1
  have ha' := zero_lt_one.trans ha.1
  rw [integral_indicator measurableSet_Ioi,integral_sub (large_int ha hd) hi,he,
    large ha hd,tail ha hd,kill,show 1-a = -a+1 by ring,rpow_add_one hd.ne']
  field_simp; ring

theorem effective (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x) :
    nu a {z | 0 < J a d x z} = ENNReal.ofReal (count a d * x) := by
  have h := rescale (zero_lt_one.trans ha.1) hx
    (measurable_const (a := (1:ℝ≥0∞)) |>.indicator (measurableSet_Ioi (a := d)))
    (indicator_of_notMem (not_lt.mpr hd.le) _)
  have he : nu a (Ioi d) = ENNReal.ofReal (count a d) := by
    have hi := (ofReal_integral_eq_lintegral_ofReal (tail_int ha hd)
      (ae_of_all _ fun _ => zero_le_one))
    rw [tail ha hd] at hi
    simpa only [ENNReal.ofReal_one,setLIntegral_one] using! hi.symm
  have hf : {z | 0 < J a d x z} = (fun z => root a x*z) ⁻¹' Ioi d :=
    Set.ext fun z => J_pos a d x z
  rw [hf,mul_comm,ENNReal.ofReal_mul hx,← he]
  rw [lintegral_indicator measurableSet_Ioi,setLIntegral_one] at h
  rw [← h]
  rw [← lintegral_indicator_one (measurableSet_Ioi.preimage (by fun_prop))]
  rfl

theorem mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x) :
    (∫⁻ z, ENNReal.ofReal (J a d x z) ∂nu a) = ENNReal.ofReal (kill a d*x) := by
  have hi := Integrable.of_integral_ne_zero ((single_mean ha hd).trans_ne (kill_pos ha hd).ne')
  rw [mul_comm,ENNReal.ofReal_mul hx,← single_mean ha hd,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => le_max_right _ _)]
  exact rescale (f := fun r => ENNReal.ofReal (max (r-d) 0)) (zero_lt_one.trans ha.1) hx
    (by fun_prop) (by simp [hd.le])

theorem mean_real (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x) :
    Integrable (J a d x) (nu a) ∧ (∫ z, J a d x z ∂nu a) = kill a d*x := by
  have hn := ae_of_all (nu a) (J_nn a d x)
  have hp := mul_nonneg (kill_pos ha hd).le hx
  have hi := (Budget.of_cap (f := J a d x) (by unfold J root; fun_prop) hn hp (mean ha hd hx).le).int
  exact ⟨hi,ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (J_nn a d x)) hp |>.mp
    ((ofReal_integral_eq_lintegral_ofReal hi hn).trans (mean ha hd hx))⟩

end StableHeat.Cut
