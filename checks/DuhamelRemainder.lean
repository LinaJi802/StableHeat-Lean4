import checks.DiracExpansion

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

lemma kernel_within : Within K K := ⟨K_meas,fun _ ht x => (K_pos ht x).le,fun _ _ _ => le_rfl⟩

lemma expand_insertion {b₂ b₃ : ℝ → ℝ} (hc : Rate b₂) (hd : Rate b₃)
    (h₂ : Control G K b₂) (h₃ : Control V K b₃)
    (he : ∀ s > 0, ∀ x, F s x = G s x + V s x) (ht : 0 < t) (x) :
    J F t x = J G t x + J V t x := by
  rw [J,J,J,← integral_add (h₂.back_integrable Free.kernel hc ht x)
                          (h₃.back_integrable Free.kernel hd ht x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hf : F r = fun z => G r z + V r z := funext (he r hr.1)
  rw [back,hf,P_add (h₂.bb Free.kernel hr.1) (h₃.bb Free.kernel hr.1)]
  rfl

namespace Majorized
variable (hv : Majorized V b) (h : Budget A b) (hu : Within K u)
  (he : Evolves K (insertPotential V u) u)
include hv h hu he

lemma split_term (n : ℕ) (ht : 0 < t) (x) :
    insertion V u n t x = insertion V K n t x + insertion V u (n+1) t x := by
  induction n generalizing t x with
  | zero => exact he t ht x
  | succ n ih =>
    refine expand_insertion (F := insertPotential V (insertion V u n)) (h.rate_n n) (h.rate_n (n+1))
      (hv.insert_bound (hv.each h kernel_within n))
      (hv.insert_bound (hv.each h hu (n+1))) ?_ ht x
    intro r hr y
    rw [insertPotential,ih hr,insertPotential,insertPotential]
    ring

lemma partial_expansion (n : ℕ) (ht : 0 < t) (x) :
    ∑ i ∈ Finset.range n, insertion V K i t x = u t x - insertion V u n t x := by
  induction n with
  | zero => simp [insertion]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,hv.split_term h hu he n ht x]
    ring

theorem expansion (ht : 0 < t) (x) :
    HasSum (fun n => insertion V K n t x) (u t x) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm (hv.absolute h kernel_within ht x).1).mpr
  simp_rw [hv.partial_expansion h hu he _ ht x]
  simpa using! ((hv.absolute h hu ht x).1.of_norm.tendsto_atTop_zero.const_sub (u t x))

end Majorized

end StableHeat.Mix

#print axioms StableHeat.Mix.kernel_within
#print axioms StableHeat.Mix.expand_insertion
#print axioms StableHeat.Mix.Majorized.split_term
#print axioms StableHeat.Mix.Majorized.partial_expansion
#print axioms StableHeat.Mix.Majorized.expansion

