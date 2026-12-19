import checks.ReadableRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The Borel version needs to coincide with the rates only on the
interval of interest. The path-dependent bound need not be integrable
over the probability space. -/

structure FiniteRates (P : ℝ → LogRates) (s t : ℝ) : Prop where
  cost : IntegrableOn (fun r => (P r).cost) (Ioc s t)
  like : IntegrableOn (fun r => (P r).like) (Ioc s t)
  gap : IntegrableOn (fun r => (P r).gap) (Ioc s t)
  likeVar : IntegrableOn (fun r => (P r).likeVar) (Ioc s t)
  gapVar : IntegrableOn (fun r => (P r).gapVar) (Ioc s t)

lemma bounded_rate {P P' : ℝ → LogRates} {M : ℝ}
    (he : P' =ᵐ[volume.restrict (Ioc s t)] P)
    (hb : ∀ᵐ r ∂volume.restrict (Ioc s t), (P r).Below M)
    (π₀ : LogRates → ℝ) (hm : Measurable (fun r => π₀ (P' r)))
    (hp : ∀ v : LogRates, v.Below M → |π₀ v| ≤ M) :
    IntegrableOn (fun r => π₀ (P r)) (Ioc s t) := by
  have hx : AEStronglyMeasurable (fun r => π₀ (P r)) (volume.restrict (Ioc s t)) :=
    hm.aestronglyMeasurable.congr (he.mono fun _ h => congrArg π₀ h)
  exact Integrable.of_bound hx M (hb.mono fun _ h => (Real.norm_eq_abs _).trans_le (hp _ h))

theorem RateRead.finite_rates {P P' : ℝ → LogRates} {M : ℝ}
    (h : RateRead P') (he : P' =ᵐ[volume.restrict (Ioc s t)] P)
    (hb : ∀ᵐ r ∂volume.restrict (Ioc s t), (P r).Below M) :
    FiniteRates P s t :=
  ⟨bounded_rate he hb LogRates.cost h.cost (fun _ v => v.cost),
   bounded_rate he hb LogRates.like h.like (fun _ v => v.like),
   bounded_rate he hb LogRates.gap h.gap (fun _ v => v.gap),
   bounded_rate he hb LogRates.likeVar h.likeVar (fun _ v => v.likeVar),
   bounded_rate he hb LogRates.gapVar h.gapVar (fun _ v => v.gapVar)⟩

lemma RateRead.comp {I H : Type*} [MeasurableSpace I] [MeasurableSpace H] {P : I → LogRates}
    (h : RateRead P) {f : H → I} (hf : Measurable f) : RateRead (P ∘ f) :=
  ⟨h.cost.comp hf,h.like.comp hf,h.gap.comp hf,h.likeVar.comp hf,h.gapVar.comp hf⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.RateRead.finite_rates
#print axioms StableHeat.Growth.Sampling.RateRead.comp

