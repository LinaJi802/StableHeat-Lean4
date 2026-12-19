import checks.ProposalBalance
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}



open ProbabilityTheory

def prefixCoins (i : ℕ) (u : Coins) (r : ℕ) := if r ≤ i then u r else 0

lemma prefixCoins_meas (i) : Measurable (prefixCoins i) := by
  refine measurable_pi_iff.mpr fun r => ?_
  by_cases h : r ≤ i
  · simp only [prefixCoins,ite_eq_left h]; exact measurable_pi_apply r
  simp only [prefixCoins,ite_eq_right h]; exact measurable_const

lemma iid_after (hi : i < j) : IndepFun (prefixCoins i) (fun u => u j) coins := by
  let extend : (↥(Iic i) → ℝ) → Coins :=
    fun u r => if h : r ≤ i then u ⟨r,h⟩ else 0
  have hm : Measurable extend := by
    refine measurable_pi_iff.mpr fun r => ?_
    by_cases h : r ≤ i
    · simp only [extend,dite_eq_left h]; exact measurable_pi_apply _
    simp only [extend,dite_eq_right h]; exact measurable_const
  have hd : Disjoint (Iic i) {j} := disjoint_singleton_right.mpr hi.not_ge
  have he : prefixCoins i = extend ∘ (fun u : Coins => fun r : Iic i => u r) := by
    ext u r
    by_cases h : r ≤ i <;> simp [prefixCoins,extend,h]
  rw [he]
  exact (iid.indepFun_set _ _ hd (fun n => measurable_pi_apply n)).comp
    hm (measurable_pi_apply (⟨j,rfl⟩ : ↥({j} : Set ℕ)))

lemma future_coin {A : Set Coins} (ha : MeasurableSet A)
    (hp : ∀ u, prefixCoins i u ∈ A ↔ u ∈ A) (hij : i < j) (hx : x ≤ 1) :
    coins (A ∩ {u | u j < x}) = coins A * ENNReal.ofReal x := by
  have hh := (iid_after hij).measure_inter_preimage_eq_mul A (Iio x) ha measurableSet_Iio
  rw [show prefixCoins i ⁻¹' A = A from Set.ext hp] at hh
  exact hh.trans (congrArg (coins A * ·) (below _ hx))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.iid_after
#print axioms StableHeat.Selection.Randomized.future_coin

