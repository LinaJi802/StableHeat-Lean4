import checks.RatioProcess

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


lemma Process.jumps [SFinite Q] (hx : Process Q N T ρ X X₀ D J)
    (hj : Changes Q N T X X₀ K) (he : J =ᵐ[roll Q a 0 T] K) :
    Process Q N T ρ X X₀ D K := by
  have hh : bracket ρ J =ᵐ[roll Q a 0 T] bracket ρ K := by
    filter_upwards [he] with q hq
    simp only [bracket,impulse,hq]
  refine ⟨hx.trace,hj,hx.mean,hx.energy.congr hh,hx.square.congr ?_⟩
  filter_upwards [hh] with q hq
  rw [secondBill,secondBill,hq]

def effLog (s : ℝ) (τ : Ω → ℝ) (E : Fee Ω) := paidUntil τ (likeJump s E)

def compRate (ρ : Ω × Mark → ℝ≥0∞) (I : Fee Ω) (q : Ω × Mark) :=
  (ρ q).toReal * (I q + 1 - exp (I q))

def logPair (s : ℝ) (τ : Ω → ℝ) (J K : Fee Ω) :=
  mixFee 1 1 (mixFee (-(1/9)) (1/9) (paidUntil τ J)
    (paidUntil (fun _ => s) (paidUntil τ J))) (paidUntil τ K)

omit m in
lemma combined_jump (s : ℝ) (τ : Ω → ℝ) {q : Ω × Mark} (h : 0 ≤ E q) :
    logPair s τ (relJump E) (corrJump s E) q = effLog s τ E q := by
  by_cases ht : q.2.1 ≤ τ q.1
  · rcases lt_or_ge s q.2.1 with hs | hs
    · simpa only [logPair,effLog,corrJump,likeJump,relJump,mixFee,paidUntil,after,
        ite_eq_left ht,ite_eq_left hs,ite_eq_right hs.not_ge,mul_zero,add_zero,one_mul]
        using correction_jump h
    simp [logPair,effLog,corrJump,likeJump,mixFee,paidUntil,after,ht,hs,hs.not_gt]
  simp [logPair,effLog,mixFee,paidUntil,ht]

lemma log_factor (h : 0 ≤ u) :
    exp (log (factor (8/9) u)) = 1 - (1/9)*(u/(1+u)) := by
  have hf := factor_range (b := 8/9) (by constructor <;> norm_num) h
  rw [Real.exp_log ((by norm_num : (0:ℝ)<8/9).trans_le hf.1),factor]
  field_simp
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.jumps
#print axioms StableHeat.Growth.Sampling.Quadratic.combined_jump
#print axioms StableHeat.Growth.Sampling.Quadratic.log_factor

