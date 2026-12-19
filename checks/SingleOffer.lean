import checks.EventAtRank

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

variable {A : Set Record} {D₀ : Set (World × Coins)}

lemma selected_integral (hc : Candidates a U.j ω S)
    (he : arrival U a d μ i ⁻¹' A = D₀) (hd : D₀ ⊆ atOffer U a d μ i)
    (u : Coins) (g : Mark → ℝ≥0∞) :
    (∫⁻ p, flag (markedAt U a d μ i A ω u p)*g p ∂N ω) =
      flag ((ω,u) ∈ D₀) * g (pick a U.j i ω) := by
  let f := fun p => flag (offer U a d μ ω u p ∧ offeredRecord i ω u p ∈ A) * g p
  have hf : (∫⁻ p, flag (markedAt U a d μ i A ω u p)*g p ∂N ω) =
      collect a U.j i ω f := by
    refine lintegral_congr fun p => ?_
    rw [markedAt,flag_and,mul_assoc]
  rw [hf,hc.collect_pick]
  unfold f
  rw [← mul_assoc,← flag_and]
  refine congrArg (· * g _) (flag_eq ?_)
  constructor
  · rintro ⟨hv,hp,ht⟩
    have h : (ω,u) ∈ atOffer U a d μ i := ⟨hv,hp⟩
    rw [← he,mem_preimage,arrival_eq h]
    exact ht
  intro hw
  have h := hd hw
  refine ⟨h.1,h.2,?_⟩
  rw [← arrival_eq h]
  exact (show (ω,u) ∈ arrival U a d μ i ⁻¹' A from he.symm ▸ hw)

def laterOffers (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (i : ℕ) (v : World × Coins) :=
  runningCost U a d μ B v.1 v.2 (pick a U.j i v.1)

lemma later_meas (U a d μ B i) : Measurable (laterOffers U a d μ B i) :=
  running_meas _ _ _ _ _ measurable_fst measurable_snd ((mpick _ _ _).comp measurable_fst)

lemma one_count (ha : a ∈ Ioo (1:ℝ) 2)
    (he : arrival U a d μ i ⁻¹' A = D₀) (hd : D₀ ⊆ atOffer U a d μ i) (hm : MeasurableSet D₀) :
    number a (markedAt U a d μ i A) = sample a D₀ := by
  refine Eq.trans ?_ (flag_integral (sample a) (I := fun v => v ∈ D₀) hm)
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  simpa only [mul_one] using selected_integral hc he hd v.2 (fun _ => 1)

lemma one_fee (ha : a ∈ Ioo (1:ℝ) 2)
    (he : arrival U a d μ i ⁻¹' A = D₀) (hd : D₀ ⊆ atOffer U a d μ i) (hm : MeasurableSet D₀)
    (B : ℝ) :
    weightedFee U a d μ B (markedAt U a d μ i A) =
      ∫⁻ v in D₀, laterOffers U a d μ B i v ∂sample a := by
  refine Eq.trans ?_ (flag_set (sample a) (I := fun v => v ∈ D₀) hm (laterOffers U a d μ B i))
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  exact selected_integral hc he hd v.2 (runningCost U a d μ B v.1 v.2)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.selected_integral
#print axioms StableHeat.Selection.Randomized.later_meas
#print axioms StableHeat.Selection.Randomized.one_count
#print axioms StableHeat.Selection.Randomized.one_fee

