import checks.LimitClaim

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

namespace Claim

omit m in
lemma combine (W : Ω → ℝ) (F F' : Edges Ω) (k : ℝ) (n : ℕ) (s t : ℝ) (w : Ω) :
    aggregate W (fun w l r => F w l r + k*F' w l r) n s t w =
      aggregate W F n s t w + k*aggregate W F' n s t w := by
  unfold aggregate
  induction n generalizing s t with
  | zero => simp only [split_zero]; ring
  | succ n ih => simp only [split_succ,ih]; ring

lemma affine (h : Claim Q N W s t F J c) (h' : Claim Q N W s t F' J' d) (k : ℝ) :
    Claim Q N W s t (fun w l r => F w l r + k*F' w l r)
      (fun q => J q + k*J' q) (c+k*d) := by
  refine ⟨h.mark.add ((MarkReal.const ℱ k).mul h'.mark),?_,?_,?_⟩
  · filter_upwards [h.jumps,h'.jumps] with w hw hw' p hp hn
    exact (hw _ hp hn).add ((hw' _ hp hn).const_mul k)
  · intro n
    simp_rw [show aggregate W (fun w l r => F w l r + k*F' w l r) n s t =
        (fun w => aggregate W F n s t w + k*aggregate W F' n s t w) from
      funext (combine W F F' k n s t)]
    exact (h.int n).add ((h'.int n).const_mul _)
  refine (h.lim.add (h'.lim.const_mul k)).congr' (Eventually.of_forall fun n => ?_)
  simp_rw [combine W F F' k n s t]
  rw [integral_add (h.int n) ((h'.int n).const_mul k),integral_const_mul]

lemma sub (h : Claim Q N W s t F J c) (h' : Claim Q N W s t F' J' d) :
    Claim Q N W s t (fun w l r => F w l r - F' w l r) (fun q => J q - J' q) (c-d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.affine h' (-1)

lemma add (h : Claim Q N W s t F J c) (h' : Claim Q N W s t F' J' d) :
    Claim Q N W s t (fun w l r => F w l r + F' w l r) (fun q => J q + J' q) (c+d) := by
  simpa only [one_mul] using h.affine h' 1

end Claim

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.combine
#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.affine
