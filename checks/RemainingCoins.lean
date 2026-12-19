import checks.CoinHistory
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

open ProbabilityTheory
def tailCoins (i : ℕ) (u : Coins) (k : ℕ) := u (i+1+k)

lemma tail_law (i : ℕ) : MeasurePreserving (tailCoins i) coins coins := by
  refine ⟨measurable_pi_iff.mpr (fun k => measurable_pi_apply _), ?_⟩
  have h : Function.Injective (fun k : ℕ => i+1+k) := fun _ _ => Nat.add_left_cancel
  exact ((iid.precomp h).map_fun_eq_infinitePi_map
    (fun k => measurable_pi_apply _)).trans
      (congrArg Measure.infinitePi (funext fun k => (marginal (i+1+k)).map_eq))

lemma iid_tail (i : ℕ) : IndepFun (prefixCoins i) (tailCoins i) coins := by
  let extend : (↥(Iic i) → ℝ) → Coins :=
    fun u r => if h : r ≤ i then u ⟨r,h⟩ else 0
  have hm : Measurable extend := by
    refine measurable_pi_iff.mpr fun r => ?_
    by_cases h : r ≤ i
    · simp only [extend,dite_eq_left h]; exact measurable_pi_apply _
    simp only [extend,dite_eq_right h]; exact measurable_const
  let shift : (↥(Ioi i) → ℝ) → Coins :=
    fun u k => u ⟨i+1+k, show i < i+1+k by omega⟩
  have hm' : Measurable shift := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hd : Disjoint (Iic i) (Ioi i) := Set.disjoint_left.mpr fun r h h' => (show i < r from h').not_ge (show r ≤ i from h)
  have he : prefixCoins i = extend ∘ (fun u : Coins => fun r : Iic i => u r) := by
    ext u r
    by_cases h : r ≤ i <;> simp [prefixCoins,extend,h]
  rw [he]
  exact (iid.indepFun_set _ _ hd (fun n => measurable_pi_apply n)).comp hm hm'

lemma coins_on_prefix {A V : Set Coins} (ha : MeasurableSet A) (hv : MeasurableSet V)
    (hp : ∀ u, prefixCoins i u ∈ A ↔ u ∈ A) :
    coins (A ∩ tailCoins i ⁻¹' V) = coins A * coins V := by
  have hh := (iid_tail i).measure_inter_preimage_eq_mul A V ha hv
  rw [show prefixCoins i ⁻¹' A = A from Set.ext hp, (tail_law i).measure_preimage hv.nullMeasurableSet] at hh
  exact hh

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.tail_law
#print axioms StableHeat.Selection.Randomized.iid_tail
#print axioms StableHeat.Selection.Randomized.coins_on_prefix

