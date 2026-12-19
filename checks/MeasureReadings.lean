import checks.SliceObservations

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

open Joint Manuscript.Mesh
variable {V : ℕ → Lone 2} {X : Lone 2}
lemma box_strip : spacetime.restrict box ≤ strip 2 := by
  unfold spacetime strip spanTime
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict box_meas,
    Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono_set _ fun v hv =>
    ⟨⟨hv.2.1,(box_time hv.1).2⟩,mem_univ _⟩

lemma box_finite : IsFiniteMeasure (spacetime.restrict box) :=
  ⟨by rw [Measure.restrict_apply_univ,box_mass]; exact ENNReal.ofReal_lt_top⟩


lemma box_in_measure {g : Lone 2 → ℝ × ℝ → ℝ} (hm : ∀ X, Measurable (g X))
    (hc : ∀ {Y : ℕ → Lone 2} {v : ℝ × ℝ}, Tendsto (fun n => Y n v) atTop (𝓝 (X v)) →
      sliceGood Y X v.1 → Tendsto (fun n => g (Y n) v) atTop (𝓝 (g X v)))
    (hv : Tendsto V atTop (𝓝 X)) :
    TendstoInMeasure (spacetime.restrict box) (fun n => g (V n)) atTop (g X) := by
  let := box_finite
  intro δ hδ
  by_contra h
  obtain ⟨D,hD,hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨j,hj,hV⟩ := exists_seq_forall_of_frequently hb
  obtain ⟨k,_,he⟩ := field_subseq (hv.comp hj)
  have hh : TendstoInMeasure (spacetime.restrict box) (fun n => g (V (j (k n)))) atTop (g X) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm _).aestronglyMeasurable)
    filter_upwards [he.filter_mono (ae_mono box_strip)] with v h
    exact hc (Y := V ∘ j ∘ k) h.1 h.2
  obtain ⟨n,hn⟩ := ((hh δ hδ).eventually hD).exists
  exact hV (k n) hn

theorem pairing_in_measure (hv : Tendsto V atTop (𝓝 X))
    {f : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry f)) (hb : ∀ x, BB (f x)) :
    TendstoInMeasure (spacetime.restrict box)
      (fun n v => pairPoint (f v.2) (V n) v.1) atTop (fun v => pairPoint (f v.2) X v.1) := by
  refine box_in_measure (g := fun X v => pairPoint (f v.2) X v.1)
    (fun Y => fixed_meas Y hm) ?_ hv
  intro Y v _ hy
  obtain ⟨c,hc⟩ := (hb v.2).bound
  exact spatial_limit hy.1 hy.2.1 hy.2.2 (hb v.2).meas hc

lemma density_in_measure (hv : Tendsto V atTop (𝓝 X)) :
    TendstoInMeasure (spacetime.restrict box)
      (fun n v => V n v) atTop (fun v => X v) :=
  box_in_measure (g := fun Y v => Y v) (fun _ => (Lp.stronglyMeasurable _).measurable)
    (fun h _ => h) hv

theorem readings_in_measure (hv : Tendsto V atTop (𝓝 X))
    (hL : 0 ≤ L) (a J) {f : Observations → ℝ} (hf : Continuous f) :
    TendstoInMeasure (spacetime.restrict box)
      (fun n v => f (fromFields a L J (V n) v)) atTop (fun v => f (fromFields a L J X v)) :=
  box_in_measure (g := fun Y v => f (fromFields a L J Y v))
    (fun Y => hf.measurable.comp (fromFields_meas a L J Y))
    (fun hu hh => (hf.tendsto _).comp (fromFields_tendsto hL a J hu hh)) hv

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.box_strip
#print axioms StableHeat.Selection.Randomized.box_in_measure
#print axioms StableHeat.Selection.Randomized.pairing_in_measure
#print axioms StableHeat.Selection.Randomized.density_in_measure
#print axioms StableHeat.Selection.Randomized.readings_in_measure

