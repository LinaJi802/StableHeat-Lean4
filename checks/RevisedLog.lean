import checks.ChangeFee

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


def logComp (ρ : Ω × Mark → ℝ≥0∞) (s : ℝ) (τ : Ω → ℝ) (E : Fee Ω) :=
  mixFee 1 1 (mixFee (-(1/9)) (1/9) (paidUntil τ (relDrift ρ E))
    (paidUntil (fun _ => s) (paidUntil τ (relDrift ρ E)))) (impulse ρ (paidUntil τ (corrJump s E)))

omit m in
lemma combined_fee (ρ : Ω × Mark → ℝ≥0∞) (s : ℝ) (τ : Ω → ℝ)
    {q : Ω × Mark} (h : 0 ≤ E q) :
    logComp ρ s τ E q = compRate ρ (effLog s τ E) q := by
  by_cases ht : q.2.1 ≤ τ q.1
  · rcases lt_or_ge s q.2.1 with hs | hs
    · simp only [logComp,compRate,effLog,relDrift,corrJump,likeJump,mixFee,impulse,paidUntil,after,
        ite_eq_left ht,ite_eq_left hs,ite_eq_right hs.not_ge]
      rw [log_factor h,← correction_jump h]
      ring
    simp [logComp,compRate,effLog,corrJump,likeJump,mixFee,impulse,paidUntil,after,ht,hs,hs.not_gt]
  simp [logComp,compRate,effLog,mixFee,impulse,paidUntil,ht]

def logCurrent (N : Noise a P ℱ) (T s : ℝ) (τ : Ω → ℝ) (X Y : Track Ω) (E : Fee Ω) :=
  let U := ratioLog (held T τ X) (held T τ Y)
  mix 1 1 (mix (-(1/9)) (1/9) U (held T (fun _ => s) U))
    (collected N (paidUntil τ (corrJump s E)))

def logPrior (N : Noise a P ℱ) (T s : ℝ) (τ : Ω → ℝ) (X X₀ Y Y₀ : Track Ω) (E : Fee Ω) :=
  let U := ratioLog (held T τ X) (held T τ Y)
  let V := ratioLog (heldAt T τ X X₀) (heldAt T τ Y Y₀)
  mix 1 1 (mix (-(1/9)) (1/9) V (heldAt T (fun _ => s) U V))
    (oldCollected N (paidUntil τ (corrJump s E)))

structure Ceiling (Q : Measure Ω) (N : Noise a P ℱ) (T s : ℝ) (τ : Ω → ℝ)
    (X Y : Track Ω) (E : Fee Ω) (B : ℝ) : Prop where
  cut : Cutoff ℱ T τ
  beginAt : s ∈ Icc (0:ℝ) T
  cap : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) (τ w), signedLog N s X Y E r w ≤ B

lemma Ceiling.reduce (hc : Ceiling Q N T s σ X Y E B) (ht : Cutoff ℱ T τ) (h : ∀ w, τ w ≤ σ w) :
    Ceiling Q N T s τ X Y E B :=
  ⟨ht,hc.beginAt,hc.cap.mono fun w hw r hr => hw r ⟨hr.1,hr.2.trans (h w)⟩⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.combined_fee
#print axioms StableHeat.Growth.Sampling.Quadratic.Ceiling.reduce

