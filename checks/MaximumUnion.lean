import checks.SquareChebyshev

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Squares
open StableHeat
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℝ} {J k n j : ℕ} {C R δ η : ℝ} {X Y : Ω → ℝ}
open Block
variable [IsProbabilityMeasure P]

theorem maximum_union (hc : 0 ≤ C)
    (hd : ∀ j ∈ Icc 1 J, normBound P (D j) C)
    (hS : ∀ j ∈ Icc 1 J, normBound P (sumThrough D j) (C*√j))
    (hδ : 0 < δ) (hη : 0 < η) :
    1 - η ≤ P.real {ω | ∀ l ≤ J, ∀ i < l,
      |sumThrough D l ω - sumThrough D i ω| ≤ δ*l + prefixAllowance C δ η} := by
  let A := 320*C^2/δ^2
  let K := 1 + A/η
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := by linarith
  let bad (k : ℕ) := {ω | 2*barrier δ K k ≤ peak (pad D J) k ω ^ 2}
  let r (k : ℕ) := 1 / ((k:ℝ)+K)
  let N := J.sqrt + 1
  have block (k : ℕ) (_hk : k ∈ Finset.range N) :
      P.real (bad k) ≤ A * (r k - r (k+1)) := by
    obtain ⟨hi,he⟩ := maximum_square hc hd hS k
    have hp : 0 ≤ᵐ[P] (fun ω => peak (pad D J) k ω ^ 2) := ae_of_all P fun _ => sq_nonneg _
    have hb : 0 < 2*barrier δ K k := by unfold barrier; positivity
    apply le_of_mul_le_mul_left _ hb
    refine (mul_meas_ge_le_integral_of_nonneg hp hi _).trans (he.trans ?_)
    have hu := one_block (C := C) hδ hK k
    have hv : (3*(k:ℝ)+1)^2 ≤ 2*((k:ℝ)^2+(2*k+1)^2) := by nlinarith [sq_nonneg ((k:ℝ)+1)]
    rw [mul_pow,mul_assoc 2]
    exact (mul_le_mul_of_nonneg_left hv (sq_nonneg C)).trans
      ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
  let B := ⋃ k ∈ Finset.range N, bad k
  have prob : P.real B ≤ η := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, P.real (bad k) := measureReal_biUnion_finset_le _ _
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
  have hB : 1 - η ≤ P.real Bᶜ := by
    have e := measureReal_union_le (μ := P) B Bᶜ
    rw [Set.union_compl_self, probReal_univ] at e
    linarith
  refine hB.trans (measureReal_mono ?_)
  intro ω hω
  have hs (n : ℕ) (hn : n ≤ J) :
      |sumThrough D n ω| ≤ (δ*n+δ*K^2)/2 := by
    apply control hδ hK
    have he := le_peak (pad D J) (k := n.sqrt) (n := n)
      ⟨Nat.sqrt_le' n,(Nat.lt_succ_sqrt' n).le⟩ ω
    rw [pad_sum,min_eq_left hn] at he
    refine (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_)
    by_contra! h
    exact hω (Set.mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hn))) h.le)
  intro l hl i hil
  have hii : (i:ℝ) ≤ (l:ℝ) := by exact_mod_cast hil.le
  refine (abs_sub _ _).trans ?_
  change _ ≤ δ*l + δ*K^2
  linarith [hs l hl, hs i (hil.le.trans hl), mul_le_mul_of_nonneg_left hii hδ.le]

end Squares

end Manuscript

#print axioms Manuscript.Squares.maximum_union

