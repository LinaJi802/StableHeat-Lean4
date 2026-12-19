import checks.FiberShift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

lemma Trace.increasing_control (hx : Trace Q ℱ T X X₀)
    (hm : ∀ᵐ w ∂Q, MonotoneOn (fun t => X t w) (Icc 0 T)) :
    ∃ c, Dominates Q 0 T c (move (mainSquare X)) (move X) := by
  obtain ⟨b,hb⟩ := hx.bound
  refine ⟨b+b,?_⟩
  filter_upwards [hb,hm] with w hw h l r hl he hr
  have h₁ := hw _ ⟨hl,he.trans hr⟩
  have h₂ := hw _ ⟨hl.trans he,hr⟩
  have h₃ : X l w ≤ X r w := h ⟨hl,he.trans hr⟩ ⟨hl.trans he,hr⟩ he
  rw [move,mainSquare,mainSquare,sq_sub_sq,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₃)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₂ h₁))
    (sub_nonneg.mpr h₃)

theorem dominated_move [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Trace Q ℱ T X X₀) (hj : Changes Q N T X X₀ J)
    (hd : Mean Q ℱ a T X (impulse ρ J)) (hy : Trace Q ℱ T Y Y₀)
    (hk : Changes Q N T Y Y₀ K)
    (hc : Dominates Q 0 T C (move Y) (move X)) :
    Mean Q ℱ a T Y (impulse ρ K) := by
  have he (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (W)
      (hw : Weight ℱ Q s W) (hn : ∀ᵐ w ∂Q, 0 ≤ W w) :=
    (endpoints hy hk hs hst ht hw).squeeze (endpoints hx hj hs hst ht hw) C₀ hs hst ht hw hn
      (hc.restrict hs ht) (hd.on_span hs ht) (hd.law s t hs hst ht W hw).symm
  apply Mean.of_nonnegative hy
  · exact (he _ _ le_rfl C₀.time le_rfl _ (Weight.const ℱ Q 0 0) (ae_of_all _ fun _ => le_rfl)).1
  exact fun _ _ hs hst ht _ hw hn => (he _ _ hs hst ht _ hw hn).2.symm

theorem Process.of_increasing [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Trace Q ℱ T X X₀) (hj : Changes Q N T X X₀ J)
    (hd : Mean Q ℱ a T X (impulse ρ J))
    (hm : ∀ᵐ w ∂Q, MonotoneOn (fun t => X t w) (Icc 0 T)) :
    Process Q N T ρ X X₀ (impulse ρ J) J := by
  obtain ⟨c,hc⟩ := hx.increasing_control hm
  have hs := dominated_move C₀ hx hj hd hx.square (hj.square hx.past) hc
  have he : impulse ρ (sqJump X₀ J) = secondBill ρ X₀ (impulse ρ J) J := by
    funext q
    unfold impulse sqJump secondBill bracket
    simp only [impulse]
    ring
  rw [he] at hs
  refine ⟨hx,hj,hd,?_,hs⟩
  have hi := hs.int.sub ((hx.carry le_rfl le_rfl hd.int).const_mul 2)
  refine hi.congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,secondBill,add_sub_cancel_left]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.dominated_move
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.of_increasing

