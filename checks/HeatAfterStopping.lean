import checks.CutoffByTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}

open Heat
variable {f g : ℝ → ℝ}


lemma heat_after_stopping (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, SPDE.eval (state a d μ t w) f ∂base a) =
      ∫ w in A, SPDE.eval (state a d μ s w) (P (t-s) f) ∂base a := by
  obtain ⟨D,hb⟩ := hf.bound
  have hd' : Data (fun x => f x + D) :=
    ⟨hf.add (BB.const D),fun x => by linarith [(abs_le.mp (hb x)).1]⟩
  have he : P (t-s) (fun x => f x + D) = fun x => P (t-s) f x + D :=
    funext fun x => (P_add hf (BB.const D) _ _).trans (by rw [P_const])
  have hx := cutoff_heat_data ha hd μ hs hst hd' hA
  simp only [he,eval_add _ hf (BB.const D),eval_add _ (hf.propagate _) (BB.const D),
    Cut.eval_const] at hx
  have hm := mass_set_by_tail ha hd μ (i := ⟨s,hs⟩) (j := ⟨t,hs.trans hst⟩) hst (A := A) hA
  change (∫ w in A, mass (state a d μ s w) ∂base a) =
    ∫ w in A, mass (state a d μ t w) ∂base a at hm
  rw [integral_add (evaluation_from_tail ha hd μ (hs.trans hst) hf).integrableOn
        ((mass_by_fatou ha hd μ (hs.trans hst)).int.const_mul D).integrableOn,
      integral_add (evaluation_from_tail ha hd μ hs (hf.propagate _)).integrableOn
        ((mass_by_fatou ha hd μ hs).int.const_mul D).integrableOn,
      integral_const_mul,integral_const_mul,hm] at hx
  exact add_right_cancel hx

/-- Formula (3.4), with bounded signed Borel tests, in the uncompleted filtration. -/
theorem cutoff_conditional_by_stops (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    (base a)[(fun w => SPDE.eval (state a d μ t w) f) | flow a s] =ᵐ[base a]
      fun w => SPDE.eval (state a d μ s w) (P (t-s) f) := by
  have hm := (SPDE.eval_meas (hf.propagate (t-s))).comp (Cut.adapted a d μ s)
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le _)
    (evaluation_from_tail ha hd μ (hs.trans hst) hf)
    (fun _ _ _ => (evaluation_from_tail ha hd μ hs (hf.propagate (t-s))).integrableOn)
    (fun _ hA _ => (heat_after_stopping ha hd μ hs hst hf hA).symm)
    hm.aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.heat_after_stopping
#print axioms Manuscript.Details.cutoff_conditional_by_stops

