import checks.LeftAtEveryTime
import StableHeat.Tail.Action
import StableHeat.Pack.Roster

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



lemma Good.points_iff (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (ht : p.1 ≤ T) (hp : N ω {p} ≠ 0) : p ∈ h.points T ↔ 0 < size a d μ ω p := by
  have hi := h.atPoint hp
  rw [h.mem]
  simp only [live,mem_ofPred_eq,show p.1 ∈ Ioc 0 T from ⟨hi.1.1,ht⟩,hi.2.1.1,true_and,and_true]
  rw [size,h.bill_eq ha hd hp, ENNReal.ofReal_pos,ENNReal.toReal_ofReal (J_nn ..)]

lemma Good.common_activity (h : Good a d μ ω) (v : Good a d ν ω)
    (ha : 0 < a) (hd : 0 ≤ d) (ho : (ν : Measure ℝ) ≤ μ) (T) : v.points T ⊆ h.points T := by
  intro p hp
  have hi := (v.supported hp).2
  have hj := v.has_atom hp
  exact (h.points_iff ha hd hi hj).mpr
    (((v.points_iff ha hd hi hj).mp hp).trans_le (h.ordered_size ha hd ho p))

lemma sum_test {ι : Type*} (S : Finset ι) (F : ι → State) (hf : BB f) :
    eval (∑ p ∈ S, F p) f = ∑ p ∈ S, eval (F p) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.sum_insert hp,eval_plus _ _ hf,ih,Finset.sum_insert hp]

lemma shot_mass (a d μ ω) (p : Mark) (t) :
    eval (source a d μ ω p t) (fun _ => 1) =
      if p.1 ≤ t then size a d μ ω p * fade a d (t-p.1) else 0 := by
  unfold source
  split
  · rename_i hp
    rw [beam_eval (size_nn ..) _ _ _ (sub_nonneg.mpr hp) (BB.const 1)]
    simp [P_const]
  exact eval_zero_state _

end StableHeat.Cut

#print axioms StableHeat.Cut.Good.points_iff
#print axioms StableHeat.Cut.Good.common_activity
#print axioms StableHeat.Cut.sum_test
#print axioms StableHeat.Cut.shot_mass

