import checks.SpectralInterface
import StableHeat.Both.Kernels
import StableHeat.Both.Mark
import StableHeat.Both.Far
import StableHeat.Both.Lower

/-! Profile comparison and the square lower bound via the Gaussian energy proof. -/
noncomputable section

namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric
variable {a h c : ℝ} {f g : ℝ → ℝ}

lemma F_lower_direct (ha : a ∈ Ioo (1:ℝ) 2) (x) : lowerF a * K 1 x ≤ F a x := by
  rw [lowerF,K_one,← mul_assoc,div_mul_cancel₀ _ Form.Z_pos.ne']
  exact (spectral_by_energy.1 a ha).lower_bound _

lemma F_upper_direct (ha : a ∈ Ioo (1:ℝ) 2) : ∃ C > 0, ∀ x, F a x ≤ C*K 2 x := by
  obtain ⟨C,hC,h⟩ := (spectral_by_energy.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  exact K_upper hC h

lemma F_bb_direct (ha : a ∈ Ioo (1:ℝ) 2) : BB (F a) := by
  refine BB.of_nonneg (spectral_by_energy.1 a ha).smooth.continuous.measurable
    (fun x => ((spectral_by_energy.1 a ha).positive x).le) (C := F a 0) ?_
  rw [F_eq ha]
  exact (Shooting.canonical a ha).le_center (Shooting.canonical_even ha)

lemma pair_F_direct (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (h : ∀ x, F a x ≤ c*K 2 x) :
    pair f (F a) ≤ c*pair f (K 2) := by
  rw [pair,pair,← integral_const_mul]
  refine integral_mono (hf.integral (F_bb_direct ha)) ((hf.integral (Kc_bb (by norm_num))).const_mul _) ?_
  intro y
  dsimp only
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h y) (hf.nn _)

end StableHeat.Both

namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE SPDE.Dynkin Geometric
open scoped ENNReal
variable {a η t s u v k : ℝ}

lemma one_wave_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (b : ℝ → ℝ) (y) (hb : 0 ≤ b y) (hw : 0 < k) (r : ℝ) :
    √(jumpRatio E b (y,r/(F a y*root a k))) =
    wave (root a (b y/k)) 1 (lin E b y k) r := by
  have hp := (spectral_by_energy.1 a ha).positive y
  have ht : 0 < root a k := rpow_pos_of_pos hw _
  have he : root a (b y/k) = root a (b y) / root a k := div_rpow hb hw.le _
  have h₁ : -(F a y*root a (b y)*(r/(F a y*root a k))) = -r*root a (b y/k) := by
    rw [he]; field_simp
  have h₂ : G E y * root a (b y)*(r/(F a y*root a k))/pair b (G E) = lin E b y k*r := by
    rw [lin,he]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [jumpRatio,hit,hit,h₁,h₂,sqrt_mul (exp_pos _).le,wave]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add,add_halves]

end StableHeat.Both

namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE SPDE.Dynkin Geometric Heat
open scoped ENNReal
variable {a η C : ℝ} {f g : ℝ → ℝ}

lemma msquare_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hf : Slice f) (hg : Slice g) :
    Measurable (square E f g) := by
  have hF := (F_bb_direct ha).meas
  have hG := (G_bb E).meas
  have hm {b : ℝ → ℝ} (hb : Slice b) : Measurable (jumpRatio E b) := by
    have hh := hb.meas
    unfold jumpRatio hit root
    fun_prop
  exact ((hm hf).sqrt.sub (hm hg).sqrt).pow_const _

lemma local_mark_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (h : Separated a η C)
    (hf : Slice f) (hg : Slice g) (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E))
    (y : ℝ) (hw : 0 < f y+g y) (hd : η*(f y+g y) ≤ |f y-g y|) :
    ENNReal.ofReal (F a y^a*(f y+g y)*C) ≤
      ∫⁻ l, ENNReal.ofReal (square E f g (y,l)) ∂nu a := by
  have hp := (spectral_by_energy.1 a ha).positive y
  have ht : 0 < root a (f y+g y) := rpow_pos_of_pos hw _
  have he := h (f y/(f y+g y)) (g y/(f y+g y))
    (div_nonneg (hf.nn _) hw.le) (div_nonneg (hg.nn _) hw.le)
    (by rw [← add_div,div_self hw.ne']) (by
      rw [← sub_div,abs_div,abs_of_pos hw]; exact (le_div_iff₀ hw).mpr hd)
    (lin E f y (f y+g y)) (div_nonneg
      (mul_nonneg (G_pos _ _).le (root_nonneg _ (div_nonneg (hf.nn _) hw.le)))
      (mul_pos hp hf').le)
    (lin E g y (f y+g y)) (div_nonneg
      (mul_nonneg (G_pos _ _).le (root_nonneg _ (div_nonneg (hg.nn _) hw.le)))
      (mul_pos hp hg').le)
  have hm : Measurable (fun l => ENNReal.ofReal (square E f g (y,l))) :=
    ((msquare_direct ha E hf hg).comp ((measurable_const (a := y)).prodMk measurable_id')).ennreal_ofReal
  rw [substitution (mul_pos hp ht) hm,mul_rpow hp.le ht.le,root_pow (zero_lt_one.trans ha.1) hw.le,
    ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg hp.le _) hw.le)]
  apply mul_le_mul_right
  refine he.trans_eq (lintegral_congr fun r => ?_)
  rw [square,one_wave_direct ha E _ _ (hf.nn _) hw,one_wave_direct ha E _ _ (hg.nn _) hw]
  rfl

lemma far_point_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hC : 0 ≤ C)
    (h : Separated a η C) (hf : Slice f) (hg : Slice g)
    (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E)) (y : ℝ) :
    ENNReal.ofReal (lowerF a^a*C*far a η f g y) ≤
      ∫⁻ l, ENNReal.ofReal (square E f g (y,l)) ∂nu a := by
  rcases (add_nonneg (hf.nn y) (hg.nn y)).eq_or_lt with hw|hw
  · simp [far,← hw]
  unfold far
  split
  next hd =>
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (local_mark_direct ha E h hf hg hf' hg' y hw hd)
    have hh := rpow_le_rpow (mul_pos (lowerF_pos ha) (K1_pos y)).le (F_lower_direct ha y)
      (zero_le_one.trans ha.1.le)
    rw [mul_rpow (lowerF_pos ha).le (K1_pos y).le] at hh
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh hw.le) hC)
  next => simp

end StableHeat.Both

namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric
open scoped ENNReal
variable {a η C b R B : ℝ} {f g : ℝ → ℝ}

lemma square_lower_direct (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hC : 0 ≤ C) (h : Separated a η C) (hf : Slice f) (hg : Slice g)
    (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E)) :
    ENNReal.ofReal (lowerF a ^ a * C * ∫ y, far a η f g y) ≤
      ∫⁻ z, ENNReal.ofReal (square E f g z) ∂spatial a := by
  have hi := far_budget ha.1 hf hg η
  have hc := mul_nonneg (rpow_nonneg (lowerF_pos ha).le a) hC
  rw [Geometric.spatial,lintegral_prod _ (msquare_direct ha E hf hg).ennreal_ofReal.aemeasurable,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.scale hc).int (hi.scale hc).nn]
  exact lintegral_mono (far_point_direct ha E hC h hf hg hf' hg')

end StableHeat.Both

#print axioms StableHeat.Both.F_lower_direct
#print axioms StableHeat.Both.F_upper_direct
#print axioms StableHeat.Both.F_bb_direct
#print axioms StableHeat.Both.pair_F_direct
#print axioms StableHeat.Both.one_wave_direct
#print axioms StableHeat.Both.msquare_direct
#print axioms StableHeat.Both.local_mark_direct
#print axioms StableHeat.Both.far_point_direct
#print axioms StableHeat.Both.square_lower_direct

