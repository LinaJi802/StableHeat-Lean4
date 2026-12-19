import StableHeat.Tilted.Bill

/-! Square bounds for a finite array with signed, possibly unbounded entries. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


structure Fluct (P : Measure Ω) (Z : ℕ → Ω → ℝ) (J : ℕ) (C r : ℝ) : Prop where
  lp : ∀ j < J, MemLp (Z j) 2 P
  const : 0 < C
  range : r ∈ Ioo (0:ℝ) 1
  est : ∀ i j, i ≤ j → j < J → (∫ ω, Z j ω * Z i ω ∂P) ≤ C*r^(j-i)

def scatter (C r : ℝ) := √(C+2*(C/(1-r)))

namespace Fluct
variable (H : Fluct P Z J C r)
include H

omit [IsProbabilityMeasure P] in
lemma square (j) (hj : j < J) : Integrable (fun ω => Z j ω ^ 2) P ∧
    (∫ ω, Z j ω ^ 2 ∂P) ≤ C :=
  ⟨(memLp_two_iff_integrable_sq (H.lp j hj).aestronglyMeasurable).mp (H.lp j hj),
    by simpa only [sq,tsub_self,pow_zero,mul_one] using H.est j j le_rfl hj⟩

omit [IsProbabilityMeasure P] in
lemma product (i j) (hj : j < J) (hi : i ∈ Finset.range j) :
    Integrable (fun ω => Z j ω * Z i ω) P :=
  (H.lp j hj).integrable_mul (H.lp i ((Finset.mem_range.mp hi).trans hj))

omit [IsProbabilityMeasure P] in
lemma dot (j) (hj : j < J) : Integrable (fun ω => Z j ω * partialSum (Z) j ω) P := by
  simp only [partialSum,Finset.mul_sum]
  exact integrable_finsetSum _ fun i hi => H.product i j hj hi

omit [IsProbabilityMeasure P] in
lemma dot_bound (j) (hj : j < J) :
    (∫ ω, Z j ω * partialSum (Z) j ω ∂P) ≤ C/(1-r) := by
  simp only [partialSum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi => H.product i j hj hi)]
  have hr := H.range.1
  have hr' := H.range.2
  have hC := H.const
  have hp : 0 < 1-r := by linarith
  have h (k : ℕ) (hk : k ≤ j) :
      (∑ i ∈ Finset.range k, (∫ ω, Z j ω * Z i ω ∂P)) ≤ C/(1-r)*r^(j-k) := by
    induction k with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply (add_le_add (ih (by omega)) (H.est k j (by omega) hj)).trans
      rw [show j-k = j-(k+1)+1 by omega,pow_succ]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hC.le (pow_nonneg hr.le (j-(k+1)))) (sq_nonneg (1-r))]
  simpa using h j le_rfl

lemma variance (n) (hn : n ≤ J) :
    Integrable (fun ω => partialSum (Z) n ω ^ 2) P ∧
      (∫ ω, partialSum (Z) n ω ^ 2 ∂P) ≤ scatter C r ^ 2 * n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    obtain ⟨hi,he⟩ := ih (by omega)
    have h (ω) : partialSum (Z) (n+1) ω ^ 2 =
        partialSum (Z) n ω ^ 2 + 2*(Z n ω * partialSum (Z) n ω) +
        Z n ω ^ 2 := by rw [partialSum,Finset.sum_range_succ,partialSum]; ring
    simp only [h]
    have hp := (H.dot n hn).const_mul 2
    refine ⟨(hi.add hp).add (H.square n hn).1,?_⟩
    have hi' : Integrable (fun ω => partialSum (Z) n ω ^ 2 +
        2 * (Z n ω * partialSum (Z) n ω)) P := hi.add hp
    rw [integral_add hi' (H.square n hn).1,integral_add hi hp,integral_const_mul,Nat.cast_succ,
      mul_add,mul_one]
    rw [add_assoc]
    refine add_le_add he ?_
    have hr := sub_pos.mpr H.range.2
    have hc := H.const
    rw [scatter,sq_sqrt (by positivity)]
    linarith only [(H.square n hn).2,H.dot_bound n hn]


lemma simultaneous (hd : 0 < δ) (he : 0 < ε) :
    1-ε ≤ P.real {ω | ∀ l ≤ J, ∀ i < l, |partialSum Z l ω - partialSum Z i ω| ≤
      δ*l+prefixAllowance (scatter C r) δ ε} := by
  have h : C ≤ scatter C r ^ 2 := by
    have hr := sub_pos.mpr H.range.2
    have hc := H.const
    rw [scatter,sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  exact prefix_bound P Z J _ _ _ hd he (fun j hj =>
    ⟨(H.square j hj).1,(H.square j hj).2.trans h⟩) H.variance

end Fluct
end StableHeat.Growth
