import checks.ArrivalRecord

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


variable {F : World → Coins → Mark → Prop}

variable {A : Set Record}

lemma knows_offer (U a d μ i) : MeasurableSet[info U a d μ i] (atOffer U a d μ i) := by
  refine MeasurableSpace.measurableSet_comap.mpr ⟨{r | r.1 = 1},
    measurable_fst (measurableSet_singleton _),?_⟩
  ext v
  by_cases h : v ∈ atOffer U a d μ i <;> simp [arrival,flag,h]

def offeredRecord (i : ℕ) (ω : World) (u : Coins) (p : Mark) : Record :=
  (1,p,pastNoise ω p,prefixCoins i u)

def markedAt (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) (A : Set Record)
    (ω : World) (u : Coins) (p : Mark) :=
  atRank a U.j i ω p ∧ offer U a d μ ω u p ∧ offeredRecord i ω u p ∈ A

lemma markedAt_seen (U a d μ i) (hA : MeasurableSet A) :
    Seen U a d μ (markedAt U a d μ i A) := by
  refine ⟨?_,
    fun h => h.2.1,fun ω u p q ht => ?_,fun ω u p => ?_⟩
  · have hm : Measurable (fun v : (World × Coins) × Mark =>
        offeredRecord i v.1.1 v.1.2 v.2) :=
      measurable_const.prodMk (measurable_snd.prodMk
        ((pastNoise_meas measurable_fst.fst measurable_snd).prodMk
          ((prefixCoins_meas _).comp measurable_fst.snd)))
    exact (matRank a U.j i measurable_fst.fst measurable_snd).inter
      ((moffer U a d μ measurable_fst.fst measurable_fst.snd measurable_snd).inter (hm hA))
  · rw [markedAt,markedAt,atRank,atRank,index_insert _ _ _ ht.le,
      offer_before _ _ _ _ _ _ ht.le,offeredRecord,offeredRecord,pastNoise_unchanged _ _ ht]
  unfold markedAt
  refine and_congr_right fun hi => ?_
  have he : prefixCoins i (prefixCoins (index a U.j ω p) u) = prefixCoins i u := by
    ext k
    by_cases hk : k ≤ i <;> simp [hi.2,prefixCoins,hk]
  simp only [offer,offeredRecord,he,prefixCoins,le_refl,ite_true]

lemma arrival_eq (hv : (ω,u) ∈ atOffer U a d μ i) :
    arrival U a d μ i (ω,u) = offeredRecord i ω u (pick a U.j i ω) := by
  simp [arrival,offeredRecord,yes hv]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.knows_offer
#print axioms StableHeat.Selection.Randomized.markedAt_seen
#print axioms StableHeat.Selection.Randomized.arrival_eq

