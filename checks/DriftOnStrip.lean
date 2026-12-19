import checks.WeightedPaymentDerivative

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

def stripSlope (ε T : ℝ) (P : Measure Ω) (X Y : Path Ω) (h : ℝ) (p : ℝ × ℝ) :=
  deriv (fun r => weightedPay q ε T P X Y p.2 r p.1) h

def stripIncome (ε T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (h : ℝ) (p : ℝ × ℝ) :=
  weightedIncome q ε T P a u v p.2 h p.1

lemma slope_on_strip (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (ht : t ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) :
    Integrable (stripSlope q ε T P X Y h) (stripMeasure s t) := by
  let F (r : ℝ) (p : ℝ × ℝ) := weightedPay q ε T P X Y p.2 r p.1
  have hd : ∀ᵐ p ∂stripMeasure s t,
      DCap (fun r => F r p) h (scoreCapAt T h μ) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    exact weightedPay_cap q hx hy ⟨hs.trans hp.1.le,hp.2.trans ht⟩ hh
      ⟨half_lt_self hh.1,hh.2⟩ he p.1
  have hm := derivative_meas (F := F) (Ioi_mem_nhds hh.1)
    (fun _ _ => pay_joint q hx hy hs t ε _ T) (hd.mono fun _ h₀ => h₀.1)
  exact (integrable_const (scoreCapAt T h μ)).mono' hm (hd.mono fun _ h₀ => h₀.2)

lemma income_on_strip (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hh : h ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) :
    Integrable (stripIncome q ε T P a u v h) (stripMeasure s t) := by
  have hm : Measurable (stripIncome q ε T P a u v h) :=
    mIncome q hx.predictable hy.predictable ε T a h measurable_snd measurable_fst
  have hd := slope_on_strip q hx hy hs ht hh he
  have hp (r) (hr : r ∈ Icc (0:ℝ) T) := pay_int q hx hy hr ⟨hh.1,hh.2.le⟩ he
  rw [stripMeasure,integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (stationary_weighted q hx hy ha hs hst ht hh x he).2.1,?_⟩
  refine (((hp t ⟨hs.trans hst,ht⟩).sub (hp s ⟨hs,hst.trans ht⟩)).sub hd.integral_prod_left).congr
    (ae_of_all _ fun x => ?_)
  have heq := (stationary_weighted q hx hy ha hs hst ht hh x he).2.2
  dsimp only [Pi.sub_apply,stripIncome,stripSlope]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (income_nn q P a T hx.nonneg hy.nonneg _ hh.1 he x)]
  rw [heq,add_sub_cancel_left]

end StableHeat.Physical

#print axioms StableHeat.Physical.slope_on_strip
#print axioms StableHeat.Physical.income_on_strip

