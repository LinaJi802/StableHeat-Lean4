import StableHeat.Mix
import StableHeat.Prefix

/-! Dyadic covariance summation and the square-integral prefix estimate. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


variable {F : ℕ → Ω → ℝ} {J : ℕ}

def centered (P : Measure Ω) (F : ℕ → Ω → ℝ) (j) (ω) := (∫ w, F j w ∂P) - F j ω

structure Weak (P : Measure Ω) (F : ℕ → Ω → ℝ) (J : ℕ) (C r : ℝ) : Prop where
  meas : ∀ j, Measurable (F j)
  bd : ∀ j ω, F j ω ∈ Icc (0:ℝ) 1
  const : 0 < C
  range : r ∈ Ioo (0:ℝ) 1
  est : ∀ i j, i ≤ j → j < J → covariance P (F j) (F i) ≤ C*r^(j-i)

def deviation (C r : ℝ) := √(1+2*(C/(1-r)))

namespace Weak
variable (H : Weak P F J C r)
include H

lemma int (j) : Integrable (F j) P :=
  Integrable.of_bound (H.meas j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (H.bd j ω).1]
    exact (H.bd j ω).2)

lemma mean (j) : (∫ ω, F j ω ∂P) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (H.bd j _).1),?_⟩
  simpa using integral_mono (H.int j) (integrable_const (1:ℝ)) (fun ω => (H.bd j ω).2)

lemma bound (j ω) : |centered P F j ω| ≤ 1 := by
  rw [centered,abs_le]
  obtain ⟨h₁,h₂⟩ := H.mean j
  obtain ⟨h₃,h₄⟩ := H.bd j ω
  constructor <;> linarith

lemma product (i j) : Integrable (fun ω => centered P F j ω * centered P F i ω) P := by
  apply Integrable.of_bound (C := 1)
    (((measurable_const.sub (H.meas j)).mul (measurable_const.sub (H.meas i))).aestronglyMeasurable)
  filter_upwards with ω
  change ‖centered P F j ω * centered P F i ω‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (H.bound _ _)).trans (H.bound _ _)

lemma cross (i j) :
    (∫ ω, centered P F j ω * centered P F i ω ∂P) = covariance P (F j) (F i) := by
  let a := ∫ ω, F j ω ∂P
  let b := ∫ ω, F i ω ∂P
  have hp : Integrable (fun ω => F j ω * F i ω) P := by
    refine Integrable.of_bound ((H.meas j).mul (H.meas i)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    obtain ⟨h₁,h₂⟩ := H.bd j ω
    obtain ⟨h₃,h₄⟩ := H.bd i ω
    change ‖F j ω * F i ω‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ h₃)]
    exact (mul_le_of_le_one_right h₁ h₄).trans h₂
  have he (ω) : centered P F j ω * centered P F i ω =
      F j ω * F i ω - a * F i ω - F j ω * b + a*b := by
    unfold centered a b; ring
  simp only [he]
  rw [integral_add ((hp.sub' ((H.int i).const_mul a)).sub' ((H.int j).mul_const b))
    (integrable_const _),integral_sub (hp.sub' ((H.int i).const_mul a)) ((H.int j).mul_const b),
    integral_sub hp ((H.int i).const_mul a),integral_const_mul,integral_mul_const,
    integral_const,probReal_univ,one_smul,covariance]
  unfold a b
  ring

lemma square (j) : Integrable (fun ω => centered P F j ω ^ 2) P ∧
    (∫ ω, centered P F j ω ^ 2 ∂P) ≤ 1 := by
  have hi : Integrable (fun ω => centered P F j ω ^ 2) P := by simpa [sq] using H.product j j
  refine ⟨hi,?_⟩
  have he (ω) : centered P F j ω ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (H.bound j ω) 2
  simpa using integral_mono hi (integrable_const (1:ℝ)) he

lemma dot (j) : Integrable (fun ω => centered P F j ω * partialSum (centered P F) j ω) P := by
  simp only [partialSum,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => H.product i j

lemma dot_bound (j) (hj : j < J) :
    (∫ ω, centered P F j ω * partialSum (centered P F) j ω ∂P) ≤ C/(1-r) := by
  simp only [partialSum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => H.product i j)]
  have hr := H.range.1
  have hr' := H.range.2
  have hC := H.const
  have hp : 0 < 1-r := by linarith
  have h (k : ℕ) (hk : k ≤ j) :
      (∑ i ∈ Finset.range k, covariance P (F j) (F i)) ≤ C/(1-r)*r^(j-k) := by
    induction k with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply (add_le_add (ih (by omega)) (H.est k j (by omega) hj)).trans
      rw [show j-k = j-(k+1)+1 by omega,pow_succ]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hC.le (pow_nonneg hr.le (j-(k+1)))) (sq_nonneg (1-r))]
  simp only [H.cross]
  simpa using h j le_rfl

lemma variance (n) (hn : n ≤ J) :
    Integrable (fun ω => partialSum (centered P F) n ω ^ 2) P ∧
      (∫ ω, partialSum (centered P F) n ω ^ 2 ∂P) ≤ deviation C r ^ 2 * n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    obtain ⟨hi,he⟩ := ih (by omega)
    have h (ω) : partialSum (centered P F) (n+1) ω ^ 2 =
        partialSum (centered P F) n ω ^ 2 + 2*(centered P F n ω * partialSum (centered P F) n ω) +
        centered P F n ω ^ 2 := by rw [partialSum,Finset.sum_range_succ,partialSum]; ring
    simp only [h]
    have hp := (H.dot n).const_mul 2
    refine ⟨(hi.add hp).add (H.square n).1,?_⟩
    have hi' : Integrable (fun ω => partialSum (centered P F) n ω ^ 2 +
        2 * (centered P F n ω * partialSum (centered P F) n ω)) P := hi.add hp
    rw [integral_add hi' (H.square n).1,integral_add hi hp,integral_const_mul,Nat.cast_succ,
      mul_add,mul_one]
    rw [add_assoc]
    refine add_le_add he ?_
    have hr := sub_pos.mpr H.range.2
    have hc := H.const
    rw [deviation,sq_sqrt (by positivity)]
    linarith only [(H.square n).2,H.dot_bound n hn]

end Weak
end StableHeat.Mix
