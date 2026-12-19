import checks.LeastCrossing

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

/-- E is the conditional mean. U records the indices outside the two cutoffs. -/
structure StepBounds (E U G : ℕ → ℝ) (d : ℝ) (J : ℕ) : Prop where
  floor : ∀ j < J, -1 ≤ E j
  bound : ∀ j < J, G (j+1) < log d → 4 ≤ E j + 5*U j
  nn : ∀ j < J, 0 ≤ U j

lemma FirstAbove.penalty (h : FirstAbove G d J i k) (hb : StepBounds E U G d J)
    (hj : j ∈ Finset.Ico i k) :
    4 ≤ E j + 5*U j + if j = k-1 then (5:ℝ) else 0 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  have ht := h₂.trans_le h.2.1
  split_ifs with he
  · linarith only [hb.floor j ht,hb.nn j ht]
  rw [add_zero]
  exact hb.bound j ht (h.2.2.2 _ (Nat.lt_succ_of_le h₁) (by omega))

lemma FirstAbove.gain (h : FirstAbove G d J i k) (hb : StepBounds E U G d J)
    (hu : (∑ j ∈ Finset.range k, U j) ≤ δ*k+D) :
    4*((k:ℝ)-i)-5*(δ*k+D+1) ≤ ∑ j ∈ Finset.Ico i k, E j := by
  have hi := h.1
  have hm : k-1 ∈ Finset.Ico i k := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have he := Finset.sum_le_sum (s := Finset.Ico i k) (fun j hj => h.penalty hb hj)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Nat.card_Ico,
    nsmul_eq_mul,Nat.cast_sub hi.le,Finset.sum_ite_eq',ite_eq_left hm,
    Finset.sum_Ico_eq_sub U hi.le] at he
  have hn : 0 ≤ ∑ j ∈ Finset.range i, U j :=
    Finset.sum_nonneg fun j hj => hb.nn j (((Finset.mem_range.mp hj).trans hi).trans_le h.2.1)
  linarith only [he,hu,hn]

end StableHeat.Restart

#print axioms StableHeat.Restart.StepBounds
#print axioms StableHeat.Restart.FirstAbove.penalty
#print axioms StableHeat.Restart.FirstAbove.gain

