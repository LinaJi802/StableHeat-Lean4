import checks.AcceptHistoryEvent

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

variable {S : Finset Mark}
open Cut (States net)

variable {E : Set Snapshot}
lemma recorded_count (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i) (hE : MeasurableSet E) :
    number a (recordedAcceptance U a d μ C K i E) =
      sample a (acceptedIndex U a d μ C K i ∩ information U a d μ i ⁻¹' E) := by
  refine Eq.trans ?_ (flag_integral (sample a) (I := fun o =>
    o ∈ acceptedIndex U a d μ C K i ∧ information U a d μ i o ∈ E)
    ((acceptedIndex_meas ..).inter ((information_meas ..) hE)))
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  simpa only [mul_one] using recorded_integral hc d μ C K i E v.2 (fun _ => 1)

lemma recorded_tail (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i) (hE : MeasurableSet E)
    (hW : MeasurableSet W) (hV : MeasurableSet V) :
    number a (freshEvent i a W V (recordedAcceptance U a d μ C K i E)) =
      ((sample a).restrict (acceptedIndex U a d μ C K i))
        ((fun o => (information U a d μ i o,laterSample U a i o)) ⁻¹' (E ×ˢ (W ×ˢ V))) := by
  have he := (information_meas U a d μ i) hE
  have hf := (laterSample_meas U a i) (hW.prod hV)
  rw [Measure.restrict_apply' (acceptedIndex_meas ..),mk_preimage_prod,inter_comm,← inter_assoc]
  refine Eq.trans ?_ (flag_integral (sample a) (I := fun o =>
    (o ∈ acceptedIndex U a d μ C K i ∧ information U a d μ i o ∈ E) ∧
      laterSample U a i o ∈ W ×ˢ V) (((acceptedIndex_meas ..).inter he).inter hf))
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  simp only [freshEvent,mem_prod,flag_and]
  have hh := recorded_integral hc d μ C K i E v.2
    (fun p => flag (future a p.1 v.1 ∈ W) * flag (tailCoins i v.2 ∈ V))
  simp only [flag_and] at hh
  exact hh

/-- The full recorded initial information and the future random input have
product law on the event of acceptance, without assuming positive probability. -/
theorem fresh_at_acceptance (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i) :
    let P := (sample a).restrict (acceptedIndex U a d μ C K i)
    MeasurePreserving (fun o => (information U a d μ i o,laterSample U a i o))
      P ((P.map (information U a d μ i)).prod (sample a)) := by
  have hm := (information_meas U a d μ i).prodMk (laterSample_meas U a i)
  refine ⟨hm,Measure.ext_prod₃ fun {E W V} hE hW hV => ?_⟩
  rw [Measure.map_apply hm (hE.prod (hW.prod hV)),
    ← recorded_tail ha U d μ C K i hE hW hV,
    number_fresh (i := i) (recorded_seen U a d μ C K i hE) (fun _ _ _ hx => hx.1) hW hV,
    recorded_count ha U d μ C K i hE,Measure.prod_prod,Measure.map_apply (information_meas ..) hE,
    Measure.restrict_apply' (acceptedIndex_meas ..),inter_comm,sample,Measure.prod_prod,mul_assoc]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.recorded_count
#print axioms StableHeat.Selection.Randomized.recorded_tail
#print axioms StableHeat.Selection.Randomized.fresh_at_acceptance

