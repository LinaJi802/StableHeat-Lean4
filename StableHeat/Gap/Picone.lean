import StableHeat.Gap.Odd

/-! A regularized ground state transform for functions vanishing at the origin. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


variable (P : Profile a)

def bdry (f : ℝ → ℝ) (b x : ℝ) :=
  (1/2:ℝ) * weight x * (P.oddV x / (P.oddG x + b)) * (f x * f x)

def bias (f : ℝ → ℝ) (x : ℝ) := weight x * ((p a - P.W x) * f x ^ 2)

def diff (f : ℝ → ℝ) (ε x : ℝ) := bias P f x * (ε / (|P.oddG x| + ε))

lemma bdry_ac (hab : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hn : ∀ x ∈ Icc s t, P.oddG x + b ≠ 0) :
    AbsolutelyContinuousOnInterval (bdry P f b) s t := by
  have hg : ContDiff ℝ 1 P.oddG := contDiff_one_iff_deriv.mpr
    ⟨fun x => (P.doddG x).differentiableAt,by
      rw [show deriv P.oddG = P.oddV from funext fun x => (P.doddG x).deriv]
      exact oddV_cont P⟩
  have hv : ContDiff ℝ 1 P.oddV := contDiff_one_iff_deriv.mpr
    ⟨fun x => (P.doddV x).differentiableAt,by
      rw [show deriv P.oddV = fun x => x*P.oddV x+2*(P.W x-p a)*P.oddG x from
        funext fun x => (P.doddV x).deriv]
      exact (continuous_id'.mul (oddV_cont P)).add
        ((continuous_const.mul (P.continuous_W.sub continuous_const)).mul (oddG_cont P))⟩
  have h : ContDiffOn ℝ 1 (fun x => P.oddV x / (P.oddG x + b)) (uIcc s t) := by
    rw [uIcc_of_le hab]
    exact hv.contDiffOn.div (hg.add contDiff_const).contDiffOn hn
  have hw : ContDiff ℝ 1 weight := by unfold weight; fun_prop
  exact ((hw.contDiffOn.absolutelyContinuousOnInterval.const_mul (1/2:ℝ)).fun_mul
    h.absolutelyContinuousOnInterval).fun_mul (hf.fun_mul hf)

lemma bdry_deriv (hn : P.oddG x+b ≠ 0) (hd : HasDerivAt f (v x) x) :
    HasDerivAt (bdry P f b)
      (excess P.W (p a) f v x + bias P f x * (b/(P.oddG x+b)) -
        (1/2:ℝ)*weight x*(v x - P.oddV x/(P.oddG x+b)*f x)^2) x := by
  apply ((((weight_deriv x).const_mul (1/2:ℝ)).mul ((P.doddV x).fun_div
    ((P.doddG x).add_const b) hn)).mul (hd.mul hd)).congr_deriv
  simp only [excess,integrand,bias,Pi.mul_apply]
  field_simp
  ring

lemma picone (hab : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, HasDerivAt f (v x) x)
    (hi : Integrable (excess P.W (p a) f v + diff P f ε))
    (hn : ∀ x ∈ Icc s t, P.oddG x + b ≠ 0)
    (hb : ∀ x ∈ Icc s t, b/(P.oddG x+b) = ε/(|P.oddG x|+ε)) :
    bdry P f b t - bdry P f b s ≤
      ∫ x in s..t, (excess P.W (p a) f v + diff P f ε) x := by
  have h := bdry_ac P hab hf hn
  rw [← h.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_ae_restrict hab h.intervalIntegrable_deriv hi.intervalIntegrable
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx hx'
  rw [(bdry_deriv P (v := v) (hn x hx') hx).deriv,hb x hx']
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (weight_pos x).le) (sq_nonneg _))

lemma picone_full (he : Function.Even P.F)
    (hf : LocalAC f) (h₀ : f 0 = 0) (hd : ∀ᵐ x, HasDerivAt f (v x) x)
    (hε : 0 < ε) (hi : Integrable (excess P.W (p a) f v + diff P f ε)) :
    0 ≤ ∫ x, (excess P.W (p a) f v + diff P f ε) x := by
  apply ge_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  have hL : -R ≤ 0 := neg_nonpos.mpr hR
  have h' := hf R hR
  have ha : AbsolutelyContinuousOnInterval f (-R) 0 :=
    h'.mono (by rw [uIcc_of_le hL,uIcc_of_le (hL.trans hR)]; exact Icc_subset_Icc_right hR)
  have hb : AbsolutelyContinuousOnInterval f 0 R :=
    h'.mono (by rw [uIcc_of_le hR,uIcc_of_le (hL.trans hR)]; exact Icc_subset_Icc_left hL)
  have hn (x) (hx : x ≤ 0) : P.oddG x ≤ 0 := by
    have hn := P.oddG_nonneg (neg_nonneg.mpr hx)
    rwa [oddG_odd P he x,neg_nonneg] at hn
  have hl := picone P (b := -ε) hL ha hd hi
    (fun x hx => (add_neg_of_nonpos_of_neg (hn x hx.2) (neg_lt_zero.mpr hε)).ne)
    (fun x hx => by rw [abs_of_nonpos (hn x hx.2),show -P.oddG x + ε = -(P.oddG x + -ε) by ring,div_neg_eq_neg_div,neg_div])
  have hr := picone P (b := ε) hR hb hd hi
    (fun x hx => (add_pos_of_nonneg_of_pos (P.oddG_nonneg hx.1) hε).ne')
    (fun x hx => by rw [abs_of_nonneg (P.oddG_nonneg hx.1)])
  have hq := add_le_add hl hr
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable
    hi.intervalIntegrable] at hq
  have hz (b) : bdry P f b 0 = 0 := by simp [bdry,h₀]
  rw [hz,hz,zero_sub,sub_zero] at hq
  refine le_trans (add_nonneg (neg_nonneg.mpr ?_) ?_) hq
  · unfold bdry
    rw [oddV_even P he R]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (weight_pos _).le)
      (div_nonpos_of_nonneg_of_nonpos (P.oddV_nonneg hR)
        (add_nonpos (hn _ hL) (neg_nonpos.mpr hε.le)))) (mul_self_nonneg _)
  · unfold bdry
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (weight_pos _).le)
      (div_nonneg (P.oddV_nonneg hR) (add_nonneg (P.oddG_nonneg hR) hε.le))) (mul_self_nonneg _)

end StableHeat.Gap

