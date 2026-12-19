import checks.AtOfferConditional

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



open scoped Classical

lemma atOffer_iff_index (hc : Candidates a U.j ω S) (hp : p ∈ S) (d μ u) :
    (ω,u) ∈ atOffer U a d μ (index a U.j ω p) ↔ offer U a d μ ω u p := by
  exact (and_iff_right ((hc.occurs_iff _).mpr ⟨p,hp,rfl⟩)).trans
    (by rw [hc.pick_eq hp rfl])

def futureSum (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (S : Finset Mark)
    (ω : World) (u : Coins) (p : Mark) :=
  ∑ q ∈ S with p.1 < q.1 ∧ offer U a d μ ω u q,
    weight a U.j * Manuscript.Marks.distance p q ^ (-B)

theorem represented_cost (hc : Candidates a U.j ω S) (hp : p ∈ S) (d μ B u) :
    laterOffers U a d μ B (index a U.j ω p) (ω,u) =
      ENNReal.ofReal (futureSum U a d μ B S ω u p) := by
  rw [laterOffers,hc.pick_eq hp rfl,running_sum hc,futureSum,
    ENNReal.ofReal_sum_of_nonneg (f := fun q => weight a U.j *
      Manuscript.Marks.distance p q ^ (-B)) (fun q _ =>
        mul_nonneg (weight_pos ..).le (rpow_nonneg (sep_nn p q) _)),Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases ht : p.1 < q.1
  · rw [price_eq _ _ ht]
    by_cases ho : offer U a d μ ω u q
    · rw [yes ho,one_mul,ite_eq_left ⟨ht,ho⟩]; rfl
    rw [no ho,zero_mul,ite_eq_right (fun h => ho h.2)]
  rw [price_zero _ _ (le_of_not_gt ht),mul_zero,ite_eq_right (fun h => ht h.1)]

lemma futureSum_pos (U a d μ B S ω u p) : 0 ≤ futureSum U a d μ B S ω u p :=
  Finset.sum_nonneg fun q _ => mul_nonneg (weight_pos ..).le (rpow_nonneg (sep_nn p q) _)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.atOffer_iff_index
#print axioms StableHeat.Selection.Randomized.represented_cost
#print axioms StableHeat.Selection.Randomized.futureSum_pos

