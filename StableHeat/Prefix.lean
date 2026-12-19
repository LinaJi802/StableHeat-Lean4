import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A uniform maximal inequality (Lemma 3.3, `lem:prefix`)

The n-th sum uses the first n variables, numbered from 0. We use
square blocks as in the manuscript. The shifted barrier (k + K)^4
handles small and large blocks at the same time, giving a uniform
constant independent of the horizon and the probability space.
-/
noncomputable section
namespace StableHeat
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def partialSum (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, D j ω

namespace Block
def idx (J k : ℕ) := Finset.Ico (k^2) (min J ((k+1)^2))

def energy (D : ℕ → Ω → ℝ) (J k : ℕ) (ω : Ω) : ℝ :=
  partialSum D (k^2) ω ^ 2 + (2*(k:ℝ)+1) * ∑ j ∈ idx J k, D j ω ^ 2

lemma card_le (J k : ℕ) : ((idx J k).card : ℝ) ≤ 2*k+1 := by
  unfold idx
  rw [Nat.card_Ico]
  exact_mod_cast (show min J ((k+1)^2) - k^2 ≤ 2*k+1 by
    have e : (k+1)^2 = k^2 + 2*k+1 := by ring
    omega)

omit [MeasurableSpace Ω] in
lemma partial_le {J n : ℕ} (D : ℕ → Ω → ℝ) (hn : n ≤ J) (ω : Ω) :
    partialSum D n ω ^ 2 ≤ 2 * energy D J n.sqrt ω := by
  let k := n.sqrt
  have hlo : k^2 ≤ n := Nat.sqrt_le' n
  have hhi : n ≤ min J ((k+1)^2) := le_min hn (Nat.lt_succ_sqrt' n).le
  let s := Finset.Ico (k^2) n
  have hs : s ⊆ idx J k := Finset.Ico_subset_Ico le_rfl hhi
  have hcard : (s.card : ℝ) ≤ 2*k+1 :=
    le_trans (by exact_mod_cast Finset.card_le_card hs) (card_le J k)
  have cauchy : (∑ j ∈ s, D j ω)^2 ≤ (s.card : ℝ) * ∑ j ∈ s, D j ω ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => D j ω)
  have more : (∑ j ∈ s, D j ω)^2 ≤ (2*(k:ℝ)+1) * ∑ j ∈ idx J k, D j ω ^ 2 := by
    refine cauchy.trans (mul_le_mul hcard ?_ (by positivity) (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have split : ∑ j ∈ s, D j ω = partialSum D n ω - partialSum D (k^2) ω :=
    Finset.sum_Ico_eq_sub (fun j => D j ω) hlo
  rw [split] at more
  change _ ≤ 2 * energy D J k ω
  unfold energy
  nlinarith [sq_nonneg (partialSum D n ω - 2 * partialSum D (k^2) ω)]

lemma energy_estimate (μ : Measure Ω) (D : ℕ → Ω → ℝ) (J k : ℕ) (C : ℝ)
    (hk : k^2 ≤ J)
    (hD : ∀ j < J, Integrable (fun ω => D j ω ^ 2) μ ∧
      (∫ ω, D j ω ^ 2 ∂μ) ≤ C^2)
    (hS : ∀ n ≤ J, Integrable (fun ω => partialSum D n ω ^ 2) μ ∧
      (∫ ω, partialSum D n ω ^ 2 ∂μ) ≤ C^2 * n) :
    Integrable (energy D J k) μ ∧
    (∫ ω, energy D J k ω ∂μ) ≤ C^2 * ((k:ℝ)^2 + (2*k+1)^2) := by
  have hj (j : ℕ) (h : j ∈ idx J k) : j < J :=
    (Finset.mem_Ico.mp h).2.trans_le (min_le_left _ _)
  have hi : ∀ j ∈ idx J k, Integrable (fun ω => D j ω ^ 2) μ :=
    fun j h => (hD j (hj j h)).1
  have hsum := (integrable_finsetSum (idx J k) hi).const_mul (2*(k:ℝ)+1)
  have hs := hS (k^2) hk
  refine ⟨hs.1.add hsum, ?_⟩
  unfold energy
  rw [integral_add hs.1 hsum, integral_const_mul, integral_finsetSum _ hi]
  have up : (∑ j ∈ idx J k, ∫ ω, D j ω ^ 2 ∂μ) ≤ (2*(k:ℝ)+1)*C^2 := by
    calc
      _ ≤ ∑ _j ∈ idx J k, C^2 := Finset.sum_le_sum fun j h => (hD j (hj j h)).2
      _ = ((idx J k).card:ℝ) * C^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le J k) (sq_nonneg _)
  have h0 := hs.2
  push_cast at h0
  linarith [mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 2*(k:ℝ)+1)]

def barrier (δ K : ℝ) (k : ℕ) : ℝ := δ^2 * (k+K)^4 / 32

lemma control {n : ℕ} {δ K s : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (hs : s^2 ≤ 2 * barrier δ K n.sqrt) :
    |s| ≤ (δ*n + δ*K^2)/2 := by
  have hk : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have h : ((n.sqrt:ℝ)+K)^2 ≤ 2*((n:ℝ)+K^2) := by
    nlinarith [sq_nonneg ((n.sqrt:ℝ)-K)]
  have hK' : 0 < K := by linarith
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  unfold barrier at hs
  have h' := (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr h
  linarith [mul_le_mul_of_nonneg_left h' (sq_nonneg δ)]

lemma one_block {δ K C : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (k : ℕ) :
    C^2 * ((k:ℝ)^2 + (2*k+1)^2) ≤
      barrier δ K k * (320*C^2/δ^2 * (1/(k+K) - 1/((↑(k+1 : ℕ) : ℝ)+K))) := by
  have hK' : 0 < K := by linarith
  have hk : 0 ≤ (k:ℝ) := by positivity
  have h₁ := (sq_le_sq₀ hk (by positivity : 0 ≤ (k:ℝ)+K)).mpr (by linarith)
  have h₂ := (sq_le_sq₀ (by positivity : 0 ≤ 2*(k:ℝ)+1)
    (by positivity : 0 ≤ 2*((k:ℝ)+K))).mpr (by linarith)
  have h₃ : (k:ℝ)^2 + (2*k+1)^2 ≤ 5*((k:ℝ)+K)^2 := by linarith
  apply (mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)).trans
  unfold barrier
  push_cast
  rw [show (k:ℝ)+1+K = (k:ℝ)+K+1 by ring]
  set x := (k:ℝ) + K
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : 0 < x := by linarith
  rw [show 1/x - 1/(x+1) = 1/(x*(x+1)) by field_simp; ring]
  calc
    _ ≤ C^2 * (5*x^2) * (2*x/(x+1)) := by
      exact le_mul_of_one_le_right (by positivity)
        ((le_div_iff₀ (by positivity : 0 < x+1)).mpr (by linarith))
    _ = _ := by field_simp; ring

end Block

open Block

/-- An explicit choice for the constant in Lemma 3.3. -/
def prefixAllowance (C δ η : ℝ) : ℝ := δ * (1 + 320*C^2/δ^2/η)^2

/-- Lemma 3.3. The two L² hypotheses are stated as integrability of the
squares and bounds on their integrals. Neither stationarity nor independence
nor martingale hypotheses are used. -/
theorem prefix_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ → Ω → ℝ) (J : ℕ) (C δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hD : ∀ j < J, Integrable (fun ω => D j ω ^ 2) μ ∧
      (∫ ω, D j ω ^ 2 ∂μ) ≤ C^2)
    (hS : ∀ n ≤ J, Integrable (fun ω => partialSum D n ω ^ 2) μ ∧
      (∫ ω, partialSum D n ω ^ 2 ∂μ) ≤ C^2 * n) :
    1 - η ≤ μ.real {ω | ∀ l ≤ J, ∀ i < l,
      |partialSum D l ω - partialSum D i ω| ≤ δ*l + prefixAllowance C δ η} := by
  let A := 320*C^2/δ^2
  let K := 1 + A/η
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := by linarith
  let bad (k : ℕ) := {ω | barrier δ K k ≤ energy D J k ω}
  let r (k : ℕ) := 1 / ((k:ℝ)+K)
  let N := J.sqrt + 1
  have block (k : ℕ) (hk : k ∈ Finset.range N) :
      μ.real (bad k) ≤ A * (r k - r (k+1)) := by
    have hk' : k ≤ J.sqrt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hkj := (Nat.pow_le_pow_left hk' 2).trans (Nat.sqrt_le' J)
    obtain ⟨hi,he⟩ := energy_estimate μ D J k C hkj hD hS
    have hp : 0 ≤ᵐ[μ] energy D J k :=
      ae_of_all μ fun ω => show 0 ≤ energy D J k ω by unfold energy; positivity
    have hb : 0 < barrier δ K k := by unfold barrier; positivity
    apply le_of_mul_le_mul_left _ hb
    exact (mul_meas_ge_le_integral_of_nonneg hp hi _).trans
      (he.trans (one_block hδ hK k))
  let B := ⋃ k ∈ Finset.range N, bad k
  have prob : μ.real B ≤ η := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, μ.real (bad k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N, A * (r k - r (k+1)) := Finset.sum_le_sum block
      _ = A * (r 0 - r N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ A * (1 / K) := by
        apply mul_le_mul_of_nonneg_left _ hA
        simp only [r, Nat.cast_zero, zero_add]
        exact sub_le_self _ (by positivity)
      _ ≤ η := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hK']
        unfold K
        field_simp
        nlinarith
  have hB : 1 - η ≤ μ.real Bᶜ := by
    have e := measureReal_union_le (μ := μ) B Bᶜ
    rw [Set.union_compl_self, probReal_univ] at e
    linarith
  refine hB.trans (measureReal_mono ?_)
  intro ω hω
  have hs (n : ℕ) (hn : n ≤ J) :
      |partialSum D n ω| ≤ (δ*n+δ*K^2)/2 := by
    apply control hδ hK
    refine (partial_le D hn ω).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    by_contra! h
    exact hω (Set.mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hn))) h.le)
  intro l hl i hil
  have hii : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hil.le
  refine (abs_sub _ _).trans ?_
  change _ ≤ δ*l + δ*K^2
  linarith [hs l hl, hs i (hil.le.trans hl), mul_le_mul_of_nonneg_left hii hδ.le]

end StableHeat
