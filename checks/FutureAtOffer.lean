import checks.FreshNoiseCounts

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

/-- Discard the history through the selected point (including the coin already used). -/
def laterSample (U : Rule) (a : ℝ) (i : ℕ) (v : World × Coins) : World × Coins :=
  (future a (pick a U.j i v.1).1 v.1, tailCoins i v.2)

lemma laterSample_meas (U a i) : Measurable (laterSample U a i) :=
  ((mbins a).comp (Manuscript.Details.random_recent measurable_fst
    ((mpick _ _ _).comp measurable_fst).fst)).prodMk ((tail_law i).measurable.comp measurable_snd)

lemma selected_future (ha : a ∈ Ioo (1:ℝ) 2)
    (he : arrival U a d μ i ⁻¹' A = D) (hd : D ⊆ atOffer U a d μ i) (hm : MeasurableSet D)
    (hW : MeasurableSet W) (hV : MeasurableSet V) :
    number a (freshEvent i a W V (markedAt U a d μ i A)) =
      ((sample a).restrict D) (laterSample U a i ⁻¹' (W ×ˢ V)) := by
  rw [Measure.restrict_apply ((laterSample_meas U a i) (hW.prod hV)),inter_comm]
  refine Eq.trans ?_ (flag_integral (sample a)
    (I := fun v => v ∈ D ∧ laterSample U a i v ∈ W ×ˢ V)
    (hm.inter ((laterSample_meas U a i) (hW.prod hV))))
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  simp only [freshEvent,mem_prod,flag_and]
  exact selected_integral hc he hd v.2
    (fun p => flag (future a p.1 v.1 ∈ W) * flag (tailCoins i v.2 ∈ V))

/-- Joint conditional law on every event known at the proposal, with no division
by the probability of that event. This includes null events. -/
theorem fresh_at_offer (ha : a ∈ Ioo (1:ℝ) 2)
    (h : MeasurableSet[info U a d μ i] D) (hd : D ⊆ atOffer U a d μ i) :
    MeasurePreserving (laterSample U a i) ((sample a).restrict D) ((sample a D) • sample a) := by
  have hm := info_le U a d μ i D h
  obtain ⟨A,hA,he⟩ := MeasurableSpace.measurableSet_comap.mp h
  refine ⟨laterSample_meas U a i,Measure.ext_prod fun {W V} hW hV => ?_⟩
  rw [Measure.map_apply (laterSample_meas U a i) (hW.prod hV),
    ← selected_future ha he hd hm hW hV,number_fresh (i := i) (markedAt_seen U a d μ i hA)
      (fun _ _ _ hx => hx.1) hW hV,
    one_count ha he hd hm,smul_apply,smul_eq_mul,sample,Measure.prod_prod,mul_assoc]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.laterSample_meas
#print axioms StableHeat.Selection.Randomized.selected_future
#print axioms StableHeat.Selection.Randomized.fresh_at_offer

