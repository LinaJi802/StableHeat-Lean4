import checks.MeckeOnEvents


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

lemma no_early_change (a d μ) (hs : s ≤ t) (F ω p) (hp : p.1 ≤ s) :
    pre a d μ t F ω p - pre a d μ s F ω p = 0 := by
  have he : p.1 ∈ Ioc 0 t ↔ p.1 ∈ Ioc 0 s := by simp [hp,hp.trans hs]
  simp only [pre,reward,he,sub_self]

def diffReward (H : ℝ → World → Mark → ℝ) (s t : ℝ) (ω : World) (p : Mark) :=
  H t ω p - H s ω p

variable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
  (hv : Moving T F (sourcePower a F)) (hm : Measurable (uncurry F))
  (hn : ∀ r x, 0 ≤ F r x) (hB : ∀ r x, |F r x| ≤ b)
include ha hd hv hm hn hB

lemma sum_price (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, sumN (diffReward (fun r => post a d μ r F) s t) ω ∂base a) =
      ∫ ω in A, price a (diffReward (fun r => pre a d μ r F) s t) ω ∂base a := by
  refine past_mecke hA ((mpost a d μ t hm).sub (mpost a d μ s hm))
    ((pre_int ha hd μ (hs.trans hst) hm hn hB).sub (pre_int ha hd μ hs hm hn hB))
    ?_ (no_early_change _ _ _ hst _)
  have hz : ∀ᵐ p ∂intensity a, 0 ≤ p.2.2 := by
    have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_pos a)
    exact Measure.quasiMeasurePreserving_snd.ae (he.mono fun _ h => h.le)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good ha hd μ),
    Measure.quasiMeasurePreserving_snd.ae hz] with p hw hp
  exact congrArg₂ (· - ·)
    (insert_value (zero_lt_one.trans ha.1) hd.le hw (restrict_test hv ht) hp)
    (insert_value (zero_lt_one.trans ha.1) hd.le hw (restrict_test hv (hst.trans ht)) hp)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.no_early_change
#print axioms StableHeat.Cut.Laplace.sum_price

