import checks.OfferDecomposition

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



lemma offer_fees (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B) :
    weightedFee U a d μ B (offer U a d μ) =
      ∑' i, ∫⁻ v in atOffer U a d μ i, laterOffers U a d μ B i v ∂sample a := by
  have he : (fun v : World × Coins => ∫⁻ p, flag (offer U a d μ v.1 v.2 p) *
      runningCost U a d μ B v.1 v.2 p ∂N v.1) =ᵐ[sample a]
      fun v => ∑' i, flag (v ∈ atOffer U a d μ i) * laterOffers U a d μ B i v := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
    obtain ⟨S,hc⟩ := hv
    exact sum_by_rank hc d μ v.2
      (running_meas U a d μ B measurable_const measurable_const measurable_id')
  rw [weightedFee,lintegral_congr_ae he,lintegral_tsum (f := fun i v =>
    flag (v ∈ atOffer U a d μ i) * laterOffers U a d μ B i v) (fun i =>
    ((mflag (I := fun v => v ∈ atOffer U a d μ i)
      (atOffer_meas ..)).mul (later_meas ..)).aemeasurable)]
  exact tsum_congr fun i => flag_set _ (I := fun v => v ∈ atOffer U a d μ i) (atOffer_meas ..) _

theorem by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hf : Affordable a d B C (widened U)) (μ) :
    weightedFee U a d μ B (offer U a d μ) ≤
      ENNReal.ofReal (feeCap a C U) * number a (offer U a d μ) := by
  rw [offer_fees ha,offer_counts ha,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← setLIntegral_condLExp (info_le U a d μ i) _ _ (knows_offer ..),
    ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (atOffer_meas ..),
    ae_restrict_of_ae (cost_conditional ha hl hd hf μ)] with v hv hc
  exact hc i hv

lemma actual_sum (hc : Candidates a U.j ω S) (d μ B u) :
    (∫⁻ p, flag (offer U a d μ ω u p) * runningCost U a d μ B ω u p ∂N ω) =
      ∑ p ∈ S, ∑ q ∈ S, actual U a d μ B ω u p q := by
  rw [hc.total]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [running_sum hc,Finset.mul_sum]
    rfl
  exact fun _ hp => flag_support hp fun h => h.1

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.offer_fees
#print axioms StableHeat.Selection.Randomized.by_conditioning
#print axioms StableHeat.Selection.Randomized.actual_sum

