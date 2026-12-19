import checks.FiniteCharge
import StableHeat.HalfLine.Filtration
import Mathlib.Probability.Martingale.Basic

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


def adjustedCharge (N : Noise a P ℱ) (J : Fee Ω) (R : Ω × ℝ → ℝ) (r : ℝ≥0) :=
  collected N J r - built R r

namespace PaidBy
variable (H : PaidBy N J R)
include H

omit [IsProbabilityMeasure P] in
lemma built_integrable (ht : 0 ≤ t) : Integrable (built R t) P :=
  (H.2.2 0 le_rfl t ht).1.integral_prod_left

lemma built_event (hs : 0 ≤ s) (hst : s ≤ t) (A : Set Ω) :
    (∫ w in A, built R t w ∂P) =
      (∫ w in A, built R s w ∂P) + ∫ w in A, rateTotal R s t w ∂P := by
  have hi := (H.2.2 0 le_rfl s hs).1
  have hj := (H.2.2 s hs t hst).1
  have hd : Disjoint (Ioc (0:ℝ) s) (Ioc s t) := disjoint_left.mpr
    (fun _ h h' => not_lt.mpr h.2 h'.1)
  have hui : IntegrableOn (built R s) A P := hi.integral_prod_left.integrableOn
  have huj : IntegrableOn (rateTotal R s t) A P := hj.integral_prod_left.integrableOn
  rw [← integral_add hui huj]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with w hw hu
  unfold built rateTotal
  rw [← Ioc_union_Ioc_eq_Ioc hs hst,setIntegral_union hd measurableSet_Ioc hw hu]

omit [IsProbabilityMeasure P] in
lemma read (t : ℝ≥0) :
    Measurable[ℱ t] (adjustedCharge N J R t) ∧ Integrable (adjustedCharge N J R t) P :=
  ⟨(collected_adapted N H.1 t).sub (H.2.1.bank.read t),
    (H.collected_integrable t.2).sub (H.built_integrable t.2)⟩

lemma event {i j : ℝ≥0} (hij : i ≤ j) (hA : MeasurableSet[ℱ i] A) :
    (∫ w in A, adjustedCharge N J R i w ∂P) = ∫ w in A, adjustedCharge N J R j w ∂P := by
  simp only [adjustedCharge,Pi.sub_apply]
  have hc (t : ℝ≥0) : IntegrableOn (collected N J (t:ℝ)) A P :=
    (H.collected_integrable t.2).integrableOn
  have hb (t : ℝ≥0) : IntegrableOn (built R (t:ℝ)) A P := (H.built_integrable t.2).integrableOn
  have he : (i:ℝ) ≤ (j:ℝ) := hij
  rw [integral_sub (hc i) (hb i),integral_sub (hc j) (hb j),
    H.increment_event i.2 he hA,H.built_event i.2 he A]
  ring_nf
  rfl

theorem martingale : Martingale (adjustedCharge N J R) (HalfLine.shorten ℱ) P := by
  constructor
  · intro i; exact (H.read i).1.stronglyMeasurable
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i.val) (H.read j).2
    (fun _ _ _ => (H.read i).2.integrableOn) (fun _ hA _ => H.event hij hA)
    (H.read i).1.aestronglyMeasurable).symm

end PaidBy

end Details

end Manuscript

#print axioms Manuscript.Details.PaidBy.built_event
#print axioms Manuscript.Details.PaidBy.event
#print axioms Manuscript.Details.PaidBy.martingale

