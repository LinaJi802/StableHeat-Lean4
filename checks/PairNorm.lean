import checks.SquareConvergence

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

variable {U V : Ω → ℝ} {Lₙ : ℕ → Ω → ℝ} {Jₙ : ℕ → Fee Ω} {Λ : Measure (Ω × Mark)}

structure PairNorm (Q : Measure Ω) (Λ : Measure (Ω × Mark)) (ρ : Ω × Mark → ℝ≥0∞)
    (U : Ω → ℝ) (I : Fee Ω) (V : Ω → ℝ) (J : Fee Ω) : Prop where
  int : Integrable (fun w => (U w - V w)^2) Q
  energy : Integrable (bracket ρ (I-J)) Λ
  norm : (∫ w, (U w - V w)^2 ∂Q) = ∫ q, bracket ρ (I-J) q ∂Λ

omit m in
lemma bracket_comm (ρ : Ω × Mark → ℝ≥0∞) (I J : Fee Ω) :
    bracket ρ (I-J) = bracket ρ (J-I) := by
  funext q
  exact congrArg ((ρ q).toReal * ·) (sub_sq_comm _ _)

lemma PairNorm.symm (h : PairNorm Q Λ ρ U I V J) : PairNorm Q Λ ρ V J U I := by
  have he : (fun w => (V w - U w)^2) = (fun w => (U w - V w)^2) :=
    funext fun _ => sub_sq_comm _ _
  refine ⟨by rw [he]; exact h.int,by rw [bracket_comm]; exact h.energy,?_⟩
  rw [he,bracket_comm]
  exact h.norm

lemma PairNorm.congr (h : PairNorm Q Λ ρ U I V J) (he : U =ᵐ[Q] W) :
    PairNorm Q Λ ρ W I V J := by
  have hh : (fun w => (U w - V w)^2) =ᵐ[Q] (fun w => (W w - V w)^2) :=
    he.mono fun w h => congrArg (fun x => (x - V w)^2) h
  exact ⟨h.int.congr hh,h.energy,(integral_congr_ae hh.symm).trans h.norm⟩

lemma Process.free_pair [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ 0 I) (g : Process Q N T ρ Y Y₀ 0 J)
    (C₀ : Balance N Q T ρ) : PairNorm Q (roll Q a 0 T) ρ
      (fun w => move X w 0 T) I (fun w => move Y w 0 T) J := by
  have hm := h.affine g C₀ 1 (-1)
  rw [show mixFee 1 (-1) (0 : Fee Ω) 0 = 0 from funext fun q => by simp [mixFee],
    show mixFee 1 (-1) I J = I-J from funext fun q => by simp [mixFee,sub_eq_add_neg]] at hm
  have he := hm.free_norm C₀.time
  have hs : (fun w => move (mix 1 (-1) X Y) w 0 T) =
      fun w => move X w 0 T - move Y w 0 T := by
    funext w
    unfold move mix
    ring
  rw [hs] at he
  exact ⟨he.mart,hm.energy,he.equals.trans (debit_integral hm.energy).2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.PairNorm.symm
#print axioms StableHeat.Growth.Sampling.Quadratic.PairNorm.congr
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.free_pair

