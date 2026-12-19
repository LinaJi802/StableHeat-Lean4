import checks.ChargeMartingale
import checks.RateTrace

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
variable {J : Fee Ω} {R : Ω × ℝ → ℝ}


lemma PaidBy.increasing (H : PaidBy N J R) (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ContinuousOn (fun t => built R t w) (Icc 0 T) ∧
      MonotoneOn (fun t => built R t w) (Icc 0 T) := by
  obtain ⟨hi,hn,_⟩ := H.2.2 0 le_rfl T ht
  filter_upwards [built_continuous ht hi,hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn]
    with w hc hw he
  refine ⟨hc,fun s _ t ht hst => ?_⟩
  have hu := Measure.restrict_mono_set (volume : Measure ℝ) (show Ioc (0:ℝ) t ⊆ Ioc 0 T from Ioc_subset_Ioc_right ht.2)
  exact setIntegral_mono_set (f := fun r => R (w,r)) (hw.mono_measure hu) (ae_mono hu he)
    (Eventually.of_forall fun _ hs => Ioc_subset_Ioc_right hst hs)

lemma observed_on_window (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ht : 0 ≤ T) (hh : 0 < h) (x) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T, receipts N (observedCharge q (fun _ => h) x X Y) 0 t w =
      receipts N (fixedCharge q a h x X Y u v) 0 t w := by
  have hp : ∀ r ∈ Ioc (0:ℝ) T, 0 < (fun _ : ℝ => h) r := fun _ _ => hh
  filter_upwards [observed_increment hx ht hp x,observed_increment hy ht hp x,N.simple_marks]
    with w hf hg hn t hT
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (markSpan_meas 0 t),ae_restrict_of_ae hn] with p hpt ha
  have hu := ha.2.1.trans_ne one_ne_zero
  have hr : p.1 ∈ Ioc (0:ℝ) T := Ioc_subset_Ioc_right hT.2 hpt
  unfold observedCharge fixedCharge jumpCharge
  dsimp only
  rw [hf p hr hu,hg p hr hu,add_sub_add_comm,add_add_add_comm]

theorem compensated_heat_jumps (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (x : ℝ) :
    let J := fixedCharge q a h x X Y u v
    let R := heatChargeRate q a h x u v
    Martingale (adjustedCharge N J R) (HalfLine.shorten ℱ) P ∧
    Earlier ℱ (built R) ∧ ∀ T ≥ (0:ℝ), ∀ᵐ w ∂P,
      ContinuousOn (fun t => built R t w) (Icc 0 T) ∧ MonotoneOn (fun t => built R t w) (Icc 0 T) ∧
      ∀ t ∈ Icc (0:ℝ) T, receipts N (observedCharge q (fun _ => h) x X Y) 0 t w =
        receipts N J 0 t w ∧ receipts N J 0 t w < ∞ := by
  have H := paid_by_rate q hx hy ha hh x
  refine ⟨H.martingale,H.2.1.bank,fun T hT => ?_⟩
  have hm := (receipts_meas N H.1 T).mono (ℱ.le T) le_rfl
  filter_upwards [H.increasing hT,observed_on_window q hx hy hT hh x,ae_lt_top hm
    (H.total_finite hT)] with w hw he hi
  exact ⟨hw.1,hw.2,fun t ht => ⟨he t ht,(lintegral_mono_set
    (show markSpan 0 t ⊆ markSpan 0 T from fun _ hp => Ioc_subset_Ioc_right ht.2 hp)).trans_lt hi⟩⟩

end Details

end Manuscript

#print axioms Manuscript.Details.PaidBy.increasing
#print axioms Manuscript.Details.observed_on_window
#print axioms Manuscript.Details.compensated_heat_jumps

