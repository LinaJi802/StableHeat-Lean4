import checks.JointStepControl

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

def FirstAbove (G : ℕ → ℝ) (d : ℝ) (J i k : ℕ) :=
  i < k ∧ k ≤ J ∧ (log d ≤ G k ∨ k = J) ∧
    ∀ j, i < j → j < k → G j < log d

lemma least_crossing (G : ℕ → ℝ) (d : ℝ) (hi : i < J) :
    ∃ k, FirstAbove G d J i k := by
  classical
  have he : ∃ k, i < k ∧ k ≤ J ∧ (log d ≤ G k ∨ k = J) :=
    ⟨J,hi,le_rfl,Or.inr rfl⟩
  obtain ⟨ha,hb,hc⟩ := Nat.find_spec he
  exact ⟨Nat.find he,ha,hb,hc,fun j hij hj => lt_of_not_ge fun hu =>
    Nat.find_min he hj ⟨hij,hj.le.trans hb,Or.inl hu⟩⟩

lemma FirstAbove.base (h : FirstAbove G d J i k) (hc : log c ≤ G J) :
    min (log c) (log d) ≤ G k := by
  rcases h.2.2.1 with he|rfl
  · exact (min_le_right _ _).trans he
  exact (min_le_left _ _).trans hc

lemma sum_height (hik : i ≤ k) (hk : k ≤ J)
    (hm : ∀ i ≤ J, 0 < M i) (a b) :
    height a (M k) k + (∑ j ∈ Finset.Ico i k, capped b (M (j+1)) (M j)) -
      p a * ((k:ℝ)-i) * log 2 ≤ height a (M i) i := by
  have he : (∑ j ∈ Finset.Ico i k, capped b (M (j+1)) (M j)) ≤
      ∑ j ∈ Finset.Ico i k, (p a * log 2 -
        (height a (M (j+1)) (j+1) - height a (M j) j)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2.trans_le hk
    have hx := height_inc (hm _ hj') (hm _ hj'.le) j a
    exact (min_le_right _ _).trans (by linarith only [hx])
  rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hik,
    Finset.sum_Ico_sub (fun j => height a (M j) j) hik] at he
  linarith only [he]

end StableHeat.Restart

#print axioms StableHeat.Restart.FirstAbove
#print axioms StableHeat.Restart.least_crossing
#print axioms StableHeat.Restart.FirstAbove.base
#print axioms StableHeat.Restart.sum_height

