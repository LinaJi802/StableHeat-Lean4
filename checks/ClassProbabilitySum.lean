import checks.RankWeightTonelli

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

def jointClass (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i k l : ℕ) :=
  pairEvent U a d μ B K i k l ∩ joined U a d μ B K H i k

lemma joint_meas (a d μ B K H i k l) (hj : 1 ≤ U.j) :
    MeasurableSet (jointClass U a d μ B K H i k l) :=
  (class_meas ..).inter (joined_meas _ _ _ _ _ _ _ _ hj)

lemma charge_integral (U a d μ B K i k l) :
    (∫ o, finished U a d μ B K i o * rowWeight U a d μ B K i l k o ∂sample a) =
      Selection.weight a U.j *
        ∫ o in pairEvent U a d μ B K i k l, finished U a d μ B K i o ∂sample a := by
  rw [← integral_const_mul,← integral_indicator (class_meas ..)]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  by_cases h : o ∈ pairEvent U a d μ B K i k l
  · rw [rowWeight,indicator_of_mem h,indicator_of_mem h,mul_comm]
  rw [rowWeight,indicator_of_notMem h,indicator_of_notMem h,mul_zero]

def rowConstant (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  pairRate H a (relax D) * (K * (4:ℝ)^B)

lemma rowConstant_pos (a B) (hk : 0 < K) (H D) : 0 < rowConstant a B K H D :=
  mul_pos (pairRate_pos ..) (mul_pos hk (by positivity))

variable (hs : Setup a d μ B K H U)
include hs

theorem sum_one_row (i l : ℕ) :
    let p := fun k => (sample a).real (jointClass U a d μ B K H i k l)
    let W := rowTotal U a d μ B K i l
    let M := finished U a d μ B K i
    let D := pairRate H a (relax U.H) * (grid l)^(-H.power)
    Summable p ∧
    ∑' k, p k ≤ D * (∫ o, M o * W o ∂sample a) ∧
    D * (∫ o, M o * W o ∂sample a) ≤
      rowConstant a B K H U.H * (grid l)^(B-H.power) * ∫ o, M o ∂sample a := by
  intro p W M D
  have hp : 0 < D := mul_pos (pairRate_pos ..) (rpow_pos_of_pos (grid_pos l) _)
  obtain ⟨_,he,hu⟩ := row_moment hs i l
  have hb : ∀ t : Finset ℕ, ∑ k ∈ t, p k ≤ D * (∫ o, M o * W o ∂sample a) := by
    intro t
    rw [← he.tsum_eq,← tsum_mul_left]
    refine (Finset.sum_le_sum ?_).trans
      ((he.summable.mul_left D).sum_le_tsum t (fun k _ => ?_))
    · intro k _
      rw [charge_integral]
      exact (one_class hs i k l).trans_eq (by unfold rate D;ring)
    rw [charge_integral]
    exact mul_nonneg hp.le (mul_nonneg (Selection.weight_pos ..).le
      (integral_nonneg_of_ae (ae_restrict_of_ae (finished_nn hs i))))
  have hn : 0 ≤ p := fun _ => measureReal_nonneg
  refine ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb,?_⟩
  refine (mul_le_mul_of_nonneg_left hu hp.le).trans_eq ?_
  unfold rowConstant D M
  rw [sub_eq_add_neg,rpow_add (grid_pos l)]
  ring

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.joint_meas
#print axioms StableHeat.Cut.Ranked.charge_integral
#print axioms StableHeat.Cut.Ranked.rowConstant_pos
#print axioms StableHeat.Cut.Ranked.sum_one_row

