import checks.StoppedLaw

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable (h : StoppedLaw Q N T ρ τ X X₀ D J)
  (g : Comparison Q N T ρ τ X X₀ D U U₀ E I)

def lastPay (W : Ω → ℝ) (s : ℝ) (τ : Ω → ℝ) (X U : Track Ω) (w : Ω) :=
  observedMove W s τ X w - observedMove W s τ U w

include g in
lemma last_at (W : Ω → ℝ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂Q, lastPay W s τ X U w =
      if s < τ w then W w * (X (τ w) w - U (τ w) w) else 0 := by
  filter_upwards [g.current] with w he
  by_cases ht : s < τ w
  · simp only [lastPay,observedMove,min_eq_left ht.le,ite_eq_left ht,he s ⟨hs,ht⟩]
    ring
  simp [lastPay,observedMove,ht,min_eq_right (not_lt.mp ht)]

include h g in
lemma last_receipts [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ) (W : Ω → ℝ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂Q, ENNReal.ofReal (lastPay W s τ X U w) =
        receipts N (tagged W s τ (J-I)) 0 T w ∧
      ENNReal.ofReal (-lastPay W s τ X U w) =
        receipts N (-(tagged W s τ (J-I))) 0 T w := by
  filter_upwards [C₀.ac.ae_le N.simple_marks,last_at g W hs,g.current,g.prior,
    g.quiet,g.law.points.jumps,h.jumps] with w hw he hn hl ho hu hx
  apply signed_last (t := τ w) hw
  · intro p hp hm
    by_cases ht : p.1 ≤ τ w
    · have hr : p.1 ∈ Ioc 0 (τ w) := ⟨hp.1,ht⟩
      simp only [tagged,onBand,paidUntil,after,ite_eq_left ht,Pi.sub_apply,← hu p hp hm,
        ← hx p hr hm,hl p.1 hr]
      split_ifs with hs' hj hj
      · rw [he,ite_eq_left (hj ▸ hs'),hj]
        ring
      · rw [hn p.1 ⟨hp.1.le,lt_of_le_of_ne ht hj⟩]
        ring
      · rw [he,ite_eq_right (hj ▸ hs'),mul_zero]
      · exact mul_zero _
    simp [tagged,onBand,paidUntil,ht,ne_of_gt (not_le.mp ht)]
  intro hne
  rw [he] at hne
  split at hne
  · rename_i hl
    have hr : τ w ∈ Ioc (0:ℝ) T := ⟨hs.trans_lt hl,(h.cut.range w).2⟩
    refine ⟨hr,?_⟩
    by_contra! h₀
    rw [(ho _ ⟨hr.1,le_rfl⟩ h₀).1,sub_self,mul_zero] at hne
    exact hne rfl
  exact (hne rfl).elim

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.last_at
#print axioms StableHeat.Growth.Sampling.Quadratic.last_receipts

