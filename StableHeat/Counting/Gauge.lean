import StableHeat.Counting.Adapted
import StableHeat.Poisson.Split

/-! The product of bounded observations of the future random measure is an ordinary Laplace functional. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

lemma sum_slab {g : ι → Mark → ℝ} (h : ∀ i, Slab a s t (g i)) (S : Finset ι) :
    Slab a s t (fun p => ∑ i ∈ S, g i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp,⟨0,by simp⟩,by simp,by simp⟩
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

variable [Fintype ι] {C : ι → Set Mark}

def gauge (s : ℝ) (C : ι → Set Mark) (r : ι → ℕ) (p : Mark) :=
  ∑ i, (r i:ℝ)*(C i ∩ after s).indicator (fun _ => (1:ℝ)) p

lemma cells (hc : ∀ i, Patch a (C i)) (s : ℝ) :
    ∃ t ≥ s, ∀ i, inside s t (C i ∩ after s) := by
  choose u hu using fun i => (hc i).upper
  obtain ⟨b,hb⟩ := (Set.finite_range u).bddAbove
  exact ⟨max s b,le_max_left ..,fun i p hp => ⟨hp.2,
    (hu i p hp.1).trans ((hb (mem_range_self i)).trans (le_max_right ..))⟩⟩

lemma slab_gauge (hc : ∀ i, Patch a (C i)) (hi : ∀ i, inside s t (C i ∩ after s)) (r) :
    Slab a s t (gauge s C r) :=
  sum_slab (fun i => (indicator_slab ((hc i).meas.inter (after_meas s))
    ((measure_mono inter_subset_left).trans_lt (hc i).finite) (hi i)).mul (r i)) Finset.univ

lemma product_eval (hc : ∀ i, Patch a (C i)) (r) (ν : Measure Mark)
    (hf : ∀ i, ν (C i ∩ after s) < ∞) :
    product C r (later s ν) = exp (-(∫ p, gauge s C r p ∂ν)) := by
  have hm i := (hc i).meas.inter (after_meas s)
  have hg (i) : Integrable (fun p => (r i:ℝ)*(C i ∩ after s).indicator (fun _ => (1:ℝ)) p) ν :=
    ((integrable_indicator_iff (hm i)).mpr (integrableOn_const (hf i).ne)).const_mul _
  rw [show (∫ p, gauge s C r p ∂ν) = _ from integral_finsetSum Finset.univ
    (f := fun i p => (r i:ℝ)*(C i ∩ after s).indicator (fun _ => (1:ℝ)) p)
    (fun i _ => hg i),← Finset.sum_neg_distrib,exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [later,Measure.restrict_apply (hc i).meas,decay,ite_eq_right (hf i).ne,
    integral_const_mul,integral_indicator (hm i),setIntegral_const,smul_eq_mul,
    mul_one,measureReal_def,← mul_neg,exp_natCast_mul]

lemma gauge_transform (R : Noise a P ℱ) (hs : 0 ≤ s) (hc : ∀ i, Patch a (C i)) (r) :
    ∀ᵐ ω ∂P, product C r (later s (R.N ω)) = exp (-raw R.N (gauge s C r) ω) := by
  obtain ⟨t,ht,hi⟩ := cells hc s
  have hf (i) := count_finite R hs ht ((hc i).meas.inter (after_meas _))
    ((measure_mono inter_subset_left).trans_lt (hc i).finite) (hi i)
  filter_upwards [ae_all_iff.mpr hf] with ω hw
  exact product_eval hc r _ hw

lemma cloud_transform (hc : ∀ i, Patch a (C i)) (s r) :
    ∀ᵐ ω ∂Cloud.base a,
      product C r (later s (Cloud.N ω)) = exp (-raw Cloud.N (gauge s C r) ω) := by
  have hf (i) := Cloud.finite_count (intensity a) ((hc i).meas.inter (after_meas s))
    ((measure_mono inter_subset_left).trans_lt (hc i).finite)
  filter_upwards [ae_all_iff.mpr hf] with ω hw
  exact product_eval hc r _ hw

end StableHeat.Counting

