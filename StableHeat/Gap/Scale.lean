import StableHeat.Gap.Gradient
import StableHeat.Gap.Physical

/-! Equivalence of the Gaussian norm in similarity and physical coordinates. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def renorm (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (√t*x) / K t (√t*x)

lemma renorm_meas (hf : Measurable f) (t) : Measurable (renorm t f) := by
  unfold renorm K
  fun_prop

lemma K_gauss (ht : 0 < t) (x) : K t (√t*x) = Z/√t * weight x := by
  rw [K_scale ht,mul_div_cancel_left₀ _ (sqrt_pos_of_pos ht).ne']

lemma renorm_norm (ht : 0 < t) (hf : Measurable f) :
    normSq (renorm t f) = ∫ x, f x ^ 2 / K t x := by
  have he : normSq (renorm t f) = P t (fun y => (f y / K t y)^2) 0 := by
    simp [P,normSq,renorm]
  rw [he,P_density (by have hm := slice K_meas t; fun_prop) ht]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_zero]
  have h := K_pos ht x
  field_simp

lemma renorm_mem (ht : 0 < t) (hf : Measurable f) :
    MemLp (renorm t f) 2 m ↔ Integrable (fun x => f x ^ 2 / K t x) := by
  have hz := Z_pos
  have hh := sqrt_pos_of_pos ht
  rw [memLp_two_iff_integrable_sq (renorm_meas hf _).aestronglyMeasurable,gaussian_integrable,
    ← integrable_comp_mul_left_iff (fun x => f x ^ 2 / K t x) hh.ne']
  have e (x) : weight x * (renorm t f x)^2 =
      (√t/Z) * (f (√t*x)^2/K t (√t*x)) := by
    have hw := weight_pos x
    rw [renorm,K_gauss ht]
    field_simp
  simp_rw [e]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_pos hh hz).ne') (fun x => f (√t*x) ^ 2 / K t (√t*x))

lemma ball_iff (ht : 0 < t) (hf : Measurable f) :
    Ball l t f D ↔ MemLp (renorm t f) 2 m ∧ normSq (renorm t f) ≤ (D*t^(-l))^2 := by
  rw [renorm_norm ht hf,renorm_mem ht hf]; rfl

lemma renorm_avg (hs : 0 < s) (hst : s < t) (hf : Measurable f) :
    renorm t (P (t-s) f) = avg (√(s/t)) ((t-s)/t) (renorm s f) := by
  have ht := hs.trans hst
  have hp := sub_pos.mpr hst
  have hm : Measurable (fun y => f y/K s y) := hf.div (slice K_meas s)
  have he (x) : √s * (√(s/t)*x) = (s*(√t*x)+(t-s)*0)/(t-s+s) := by
    have hz := sqrt_pos_of_pos ht
    rw [sqrt_div hs.le,sub_add_cancel,mul_zero,add_zero]
    field_simp
    rw [sq_sqrt hs.le,sq_sqrt ht.le]; ring
  ext x
  change (P (t-s) f (√t*x) / K t (√t*x)) = P ((t-s)/t)
    (fun y => (fun z => f z/K s z) (√s*y)) (√(s/t)*x)
  rw [P_scale_space (fun z => f z/K s z) hs.le,he,
    show s*((t-s)/t) = (t-s)*s/(t-s+s) by rw [sub_add_cancel]; ring,
    P_density hm (by positivity),P_density hf hp,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  have hw := bridge hp hs (√t*x) 0 y
  rw [sub_zero,sub_zero,sub_add_cancel] at hw
  rw [sub_add_cancel]
  have h₁ := K_pos hs y
  have h₂ := K_pos ht (√t*x)
  rw [div_eq_iff h₂.ne',← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff h₁.ne']
  linear_combination f y * hw

lemma heat_energy (hs : 0 < s) (hst : s < t) (hf : Measurable f)
    (hi : MemLp (renorm s f) 2 m) :
    ∃ v, H1 (renorm t (P (t-s) f)) v ∧
     normSq (renorm t (P (t-s) f)) + (t-s)/s * normSq v ≤ normSq (renorm s f) := by
  have ht := hs.trans hst
  have hp := sub_pos.mpr hst
  have he : √(s/t)^2 + (t-s)/t = 1 := by rw [sq_sqrt (by positivity)]; field_simp; ring
  have h := dissipation (by positivity) (by positivity) he (renorm_meas hf s) hi
  rw [sq_sqrt (by positivity),show (t-s)/t/(s/t) = (t-s)/s by field_simp] at h
  rw [renorm_avg hs hst hf]
  exact ⟨_,h⟩

end StableHeat.Gap
