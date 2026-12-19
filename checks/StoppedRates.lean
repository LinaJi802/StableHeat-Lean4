import checks.GapClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Package the pointwise estimates for the two log processes; every
coefficient here is an integral over the full spatial and mark variables. -/

structure LogRates where
  cost : ℝ
  like : ℝ
  gap : ℝ
  likeVar : ℝ
  gapVar : ℝ

def rates (a D r x : ℝ) (f g : ℝ → ℝ) : LogRates :=
  let V := infiniteTest a r x
  ⟨U a r V g + J a D r V f g, full a r V f g (entropyRate D),
    full a r V f g (drift (8/9) D), full a r V f g (variation D),
    full a r V f g (bracket (8/9) D)⟩

structure LogRates.Controls (v : LogRates) (C : ℝ) : Prop where
  nonneg : 0 ≤ v.cost
  like : v.like ≤ v.cost / 144
  gap : -1 + 7/18 * v.cost ≤ v.gap
  likeVar : v.likeVar ≤ v.cost / 64
  gapVar : v.gapVar ≤ C*(v.cost + 1)

lemma bracketConstant_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < bracketConstant a := by
  have := pos ha
  have := logConstant_nn a
  have := one_lt_p ha
  have := sub_pos.mpr ha.1
  have := zero_lt_one.trans ha.1
  unfold bracketConstant
  positivity

theorem rates_control (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hp : p a < 10/9) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    (rates a D r x f g).Controls (bracketConstant a) := by
  have hv := infinite_data ha hr x
  have hJ := J_nn S ha hv hD hr.le
  have hU : 0 ≤ U a r (infiniteTest a r x) g := mul_nonneg hr.le
    (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  have hb : (8/9 : ℝ) ∈ Icc (8/9:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have hl := likelihood_rates S ha hv hD hr.le
  have hg := glog S ha hp hb hr he hD
  have hk := bracket_estimate S ha hb hr he hD hu
  exact ⟨add_nonneg hU hJ, hl.1.2.2.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hU) (by norm_num)),
    hg.2.2.2.trans hg.2.2.1,hl.2.1.2.2.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hU) (by norm_num)),hk.2⟩

variable {P : ℝ → LogRates}

def acc (l t : ℝ) (f : ℝ → ℝ) := ∫ s in Ioc (l/2) t, f s

structure RatesOn (l t C : ℝ) (P : ℝ → LogRates) : Prop where
  controls : ∀ᵐ s ∂volume.restrict (Ioc (l/2) t), (P s).Controls C
  like : IntegrableOn (fun s => (P s).like) (Ioc (l/2) t)
  gap : IntegrableOn (fun s => (P s).gap) (Ioc (l/2) t)
  likeVar : IntegrableOn (fun s => (P s).likeVar) (Ioc (l/2) t)
  gapVar : IntegrableOn (fun s => (P s).gapVar) (Ioc (l/2) t)

namespace RatesOn
variable (H : RatesOn l t C P)
include H

theorem total (hc : 0 ≤ C) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => (P s).cost) (Ioc (l/2) t))
    (hb : acc l t (fun s => (P s).cost) ≤ 9*t) :
    acc l t (fun s => (P s).like) ≤ t/16 ∧
    -t + 7/18 * acc l t (fun s => (P s).cost) ≤ acc l t (fun s => (P s).gap) ∧
    acc l t (fun s => (P s).likeVar) ≤ 9*t/64 ∧
    acc l t (fun s => (P s).gapVar) ≤ C*(10*t) := by
  have hl' : max (t-l/2) 0 ≤ t := max_le (by linarith only [hl]) ht
  have hf : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (l/2) t) := integrableOn_const
  have hlr := integral_mono_ae H.like (hi.div_const 144) (H.controls.mono fun _ hv => hv.like)
  have hlg := integral_mono_ae (hf.neg.add (hi.const_mul (7/18))) H.gap
    (H.controls.mono fun _ hv => hv.gap)
  have hqr := integral_mono_ae H.likeVar (hi.div_const 64)
    (H.controls.mono fun _ hv => hv.likeVar)
  have hqg := integral_mono_ae H.gapVar ((hi.add hf).const_mul C)
    (H.controls.mono fun _ hv => hv.gapVar)
  rw [integral_add' hf.neg (hi.const_mul (7/18))] at hlg
  rw [integral_const_mul,integral_add' hi hf] at hqg
  simp only [integral_div,Pi.neg_apply,
    integral_const_mul,setIntegral_const,volume_real_Ioc,smul_eq_mul,mul_one] at hlr hlg hqr hqg
  unfold acc at *
  refine ⟨by linarith only [hlr,hb],by linarith only [hlg,hl'],by linarith only [hqr,hb],?_⟩
  exact hqg.trans (mul_le_mul_of_nonneg_left (by linarith only [hl',hb]) hc)

end RatesOn

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bracketConstant_pos
#print axioms StableHeat.Growth.Sampling.rates_control
#print axioms StableHeat.Growth.Sampling.RatesOn.total

