import checks.SquareByRank

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

def jointSum (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i : ℕ) :=
  ∑' l, ∑' k, sample a (jointClass U a d μ B K H i k l)

lemma ordered_expectation (a d μ B K H) (hj : 1 ≤ U.j) :
    (∫⁻ o, orderedCount U a d μ B K H o ∂sample a) =
      ∑' i, jointSum U a d μ B K H i := by
  have hm (i l k) : Measurable (fun o => flag (o ∈ jointClass U a d μ B K H i k l)) :=
    mflag (joint_meas _ _ _ _ _ _ _ _ _ hj)
  unfold orderedCount jointSum
  rw [lintegral_tsum (fun i => (Measurable.tsum (fun l =>
    Measurable.tsum (hm i l))).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_tsum (fun l => (Measurable.tsum (hm i l)).aemeasurable)]
  refine tsum_congr fun l => ?_
  rw [lintegral_tsum (fun k => (hm i l k).aemeasurable)]
  exact tsum_congr fun k => flag_integral _ (I := fun o =>
    o ∈ jointClass U a d μ B K H i k l) (joint_meas _ _ _ _ _ _ _ _ _ hj)

variable (hs : Setup a d μ B K H U)
include hs

theorem square_tonelli :
    (∫⁻ o, (countS U a d μ B K H o)^2 ∂sample a) =
      (∫⁻ o, countS U a d μ B K H o ∂sample a) + 2 * ∑' i, jointSum U a d μ B K H i := by
  rw [← ordered_expectation a d μ B K H hs.hj,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞),
    ← lintegral_add_left (mcountS _ _ _ _ _ _ hs.hj)]
  refine lintegral_congr_ae ?_
  filter_upwards [good_list hs.ha U.j] with o ho
  exact square_decompose ho.choose_spec d μ B K H

theorem one_dyadic_row (i l : ℕ) :
    (∑' k, sample a (jointClass U a d μ B K H i k l)) ≤
      ENNReal.ofReal (rowConstant a B K H U.H * (grid l)^(B-H.power)) *
        ∫⁻ o, ENNReal.ofReal (finished U a d μ B K i o) ∂sample a := by
  obtain ⟨hp,hb,hc⟩ := later_sum hs i l
  have he := ENNReal.ofReal_le_ofReal (hb.trans hc)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hp,
    ENNReal.ofReal_mul (mul_nonneg (rowConstant_pos _ _ hs.hK ..).le
      (rpow_nonneg (grid_pos l).le _)),
    ofReal_integral_eq_lintegral_ofReal (finished_int hs i) (finished_nn hs i)] at he
  have hh : Function.support (fun k => sample a (jointClass U a d μ B K H i k l)) ⊆ Ioi i := by
    intro k hk
    exact probability_support hs i l (show (sample a).real (jointClass U a d μ B K H i k l) ≠ 0 by
      intro h
      apply hk
      exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans
        ((congrArg ENNReal.ofReal h).trans ENNReal.ofReal_zero))
  rw [← tsum_subtype_eq_of_support_subset hh]
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using he

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.ordered_expectation
#print axioms StableHeat.Cut.Ranked.square_tonelli
#print axioms StableHeat.Cut.Ranked.one_dyadic_row

