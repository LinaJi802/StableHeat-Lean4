import checks.PredictableCharge

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid
variable {K : ℝ → ℝ} (q : Jump.Tune)

omit m in
lemma charge_rate (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < K s) (x)
    (hf : Represents (preState X (s,w)) (u s w))
    (hg : Represents (preState Y (s,w)) (v s w)) :
    (∫⁻ z, ENNReal.ofReal (jumpCharge q a K x X Y u v (w,s,z)) ∂marks a) =
      ENNReal.ofReal (q.J a (K s) x (u s w) (v s w)) := by
  have he := q.charge_budget ha hk hf.slice hg.slice x
  rw [Jump.Tune.J,ofReal_integral_eq_lintegral_ofReal he.int he.nn]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal (charge_at_density q K x hf hg z)

theorem jump_compensation (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t) (hk : Measurable K)
    (hp : ∀ r ∈ Ioc s t, 0 < K r) (x) (hA : MeasurableSet[ℱ s] A) :
    (∫⁻ w in A, receipts N (jumpCharge q a K x X Y u v) s t w ∂P) =
    ∫⁻ w in A, (∫⁻ r in Ioc s t, ENNReal.ofReal (q.J a (K r) x (u r w) (v r w))) ∂P := by
  have hu := hs.trans ht
  have hm := charge_predictable q hx hy ha hk x
  have h₁ := interval_event (first_balance N hu) hs le_rfl hA hm.ofReal
  simp only [Pi.one_apply,one_mul] at h₁
  refine h₁.trans ?_
  have hL := hm.meas.ennreal_ofReal
  rw [roll,lintegral_prod _ hL.aemeasurable]
  have hx' := Measure.ae_ae_of_ae_prod (clock_represents (hx.segment t) ha hu)
  have hy' := Measure.ae_ae_of_ae_prod (clock_represents (hy.segment t) ha hu)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hx',ae_restrict_of_ae hy'] with w hf hg
  rw [ticks,lintegral_prod (fun z : Mark => ENNReal.ofReal (jumpCharge q a K x X Y u v (w,z)))
    (hL.comp (measurable_prodMk_left (x := w))).aemeasurable]
  have hl := Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc hs (le_refl t))
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hl hf,ae_mono hl hg] with r hr h₁ h₂
  exact charge_rate q ha (hp r hr) x h₁ h₂

end Details

end Manuscript

#print axioms Manuscript.Details.charge_rate
#print axioms Manuscript.Details.jump_compensation

