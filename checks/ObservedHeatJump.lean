import checks.ConditionalCompensation
import checks.SegmentAtoms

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

def nowHeat (K : ℝ → ℝ) (x : ℝ) (X : SPDE.Path Ω) (z : Ω × Mark) :=
  M (K z.2.1) x (X z.2.1 z.1)

def observedCharge (K : ℝ → ℝ) (x : ℝ) (X Y : SPDE.Path Ω) (z : Ω × Mark) :=
  q.rem (priorHeat K x X z - priorHeat K x Y z) (priorHeat K x X z + priorHeat K x Y z)
    (nowHeat K x X z - nowHeat K x Y z) (nowHeat K x X z + nowHeat K x Y z)

theorem observed_increment (hx : SPDE.Solution N μ X u) (ht : 0 ≤ t)
    (hp : ∀ r ∈ Ioc s t, 0 < K r) (x) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc s t → N.N w {p} ≠ 0 →
      nowHeat K x X (w,p) = priorHeat K x X (w,p) + markHeat a K x u (w,p) := by
  filter_upwards [segment_at_atom (hx.segment t) ht,N.simple_marks,hx.cadlag]
    with w hw hn hc p hpt ha
  obtain ⟨h₁,h₂⟩ := (hn.atom ha).1
  have hu := mul_nonneg (rpow_nonneg (hx.nonneg p.1 w p.2.1) (1/a)) h₂.le
  change M (K p.1) x (X p.1 w) = M (K p.1) x (preState X (p.1,w)) +
    heatTest (K p.1) x p.2.1 * (u p.1 w p.2.1)^(1/a) * p.2.2
  rw [hw p ⟨hpt.2,ha⟩,pre_eq hc h₁,M,M,
    Cut.place_eval _ _ hu (heatTest_data (hp p.1 hpt) x).toBB]
  ring

theorem receipt_identification (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ht : 0 ≤ t) (hp : ∀ r ∈ Ioc s t, 0 < K r) (x) :
    receipts N (observedCharge q K x X Y) s t =ᵐ[P]
      receipts N (jumpCharge q a K x X Y u v) s t := by
  filter_upwards [observed_increment hx ht hp x,observed_increment hy ht hp x,N.simple_marks]
    with w hf hg hn
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (markSpan_meas s t),ae_restrict_of_ae hn] with p hpt ha
  have hu := ha.2.1.trans_ne one_ne_zero
  unfold observedCharge jumpCharge
  dsimp only
  rw [hf p hpt hu,hg p hpt hu,add_sub_add_comm,add_add_add_comm]

end Details

end Manuscript

#print axioms Manuscript.Details.observed_increment
#print axioms Manuscript.Details.receipt_identification

