import checks.FutureOfferSum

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



variable {g : Mark → ℝ≥0∞}

lemma rank_piece (hc : Candidates a U.j ω S) (d μ u i) (g : Mark → ℝ≥0∞) :
    (∫⁻ p, flag (atRank a U.j i ω p) * (flag (offer U a d μ ω u p) * g p) ∂N ω) =
    flag ((ω,u) ∈ atOffer U a d μ i) * g (pick a U.j i ω) := by
  change collect _ _ _ _ _ = _
  rw [hc.collect_pick,← mul_assoc,← flag_and]
  rfl

lemma sum_by_rank (hc : Candidates a U.j ω S) (d μ u) (hg : Measurable g) :
    (∫⁻ p, flag (offer U a d μ ω u p) * g p ∂N ω) =
    ∑' i, flag ((ω,u) ∈ atOffer U a d μ i) * g (pick a U.j i ω) := by
  let f := fun i p => flag (atRank a U.j i ω p) * (flag (offer U a d μ ω u p) * g p)
  have hm (i) : Measurable (f i) :=
    (mflag (matRank _ _ _ measurable_const measurable_id')).mul
      ((mflag (moffer _ _ _ _ measurable_const measurable_const measurable_id')).mul hg)
  refine Eq.trans ?_ (tsum_congr fun i => rank_piece hc d μ u i g)
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  refine lintegral_congr fun p => ?_
  rw [tsum_eq_single (index a U.j ω p)]
  · by_cases hp : eligible a U.j p
    · unfold f
      rw [show flag (atRank a U.j (index a U.j ω p) ω p) = 1 from
        yes ⟨hp,rfl⟩,one_mul]
    simp [f,no (show ¬offer U a d μ ω u p from fun h => hp h.1)]
  intro i hi
  simp [f,no (show ¬atRank a U.j i ω p from fun h => hi h.2.symm)]

lemma offer_counts (ha : a ∈ Ioo (1:ℝ) 2) (U d μ) :
    number a (offer U a d μ) = ∑' i, sample a (atOffer U a d μ i) := by
  have he : (fun v : World × Coins => ∫⁻ p, flag (offer U a d μ v.1 v.2 p) ∂N v.1)
      =ᵐ[sample a] fun v => ∑' i, flag (v ∈ atOffer U a d μ i) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
    obtain ⟨S,hc⟩ := hv
    simpa only [mul_one] using sum_by_rank hc d μ v.2 (measurable_const (a := (1:ℝ≥0∞)))
  rw [number,lintegral_congr_ae he,lintegral_tsum (fun i =>
    (mflag (I := fun v => v ∈ atOffer U a d μ i) (atOffer_meas ..)).aemeasurable)]
  exact tsum_congr fun i => flag_integral _ (I := fun v => v ∈ atOffer U a d μ i) (atOffer_meas ..)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.rank_piece
#print axioms StableHeat.Selection.Randomized.sum_by_rank
#print axioms StableHeat.Selection.Randomized.offer_counts

