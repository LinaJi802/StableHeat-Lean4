import checks.ExitProjection

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A countable family of deterministic sections suffices to select
a jointly measurable version strictly before a random exit. -/
variable {I : Type*} [MeasurableSpace I] {P : Measure I}
    {E : I → ℝ} {Y K : I → ℝ → ℝ}

lemma full_subset {p : I → Prop} (h : ∀ᵐ w ∂P, p w) :
    ∃ A : Set I, MeasurableSet A ∧ (∀ᵐ w ∂P, w ∈ A) ∧ ∀ w ∈ A, p w := by
  obtain ⟨B,hB,h₁,h₂⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Bᶜ,h₁.compl,?_,fun w hw => by_contra fun hn => hw (hB hn)⟩
  simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using h₂

open Joint.Round in
theorem right_version (hE : AEMeasurable E P)
    (hm : ∀ n, AEMeasurable (fun w => Y w (Joint.Round.q n)) P)
    (hr : ∀ᵐ w ∂P, ∀ t ∈ Ico s (E w), ContinuousWithinAt (Y w) (Ici t) t) :
    ∃ Z : I × ℝ → ℝ, Measurable Z ∧ ∀ᵐ w ∂P, ∀ t ∈ Ico s (E w), Z (w,t) = Y w t := by
  let d (n : ℕ) := (hm n).mk _
  let D (j : ℕ) := fun z : I × ℝ => d (idx j z.2) z.1
  have hd (j) : Measurable (D j) :=
    Joint.Round.sample (Y := fun n z => d n z.1) ((midx j).comp measurable_snd)
      (fun n => (hm n).measurable_mk.comp (f := fun z : I × ℝ => z.1) measurable_fst)
  have hh : ∀ᵐ w ∂P, ∀ n, Y w (Joint.Round.q n) = d n w := ae_all_iff.mpr fun n => (hm n).ae_eq_mk
  obtain ⟨A,hA,hp,ha⟩ := full_subset ((hE.ae_eq_mk.and hr).and hh)
  let B := {z : I × ℝ | z.1 ∈ A ∧ s ≤ z.2 ∧ z.2 < hE.mk E z.1}
  have hb : MeasurableSet B :=
    (measurable_fst hA).inter ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hE.measurable_mk.comp measurable_fst)))
  refine ⟨B.indicator (Function.uncurry Y),?_,?_⟩
  · refine measurable_of_tendsto_metrizable (fun j => (hd j).indicator hb)
      (tendsto_pi_nhds.mpr fun z => ?_)
    by_cases hz : z ∈ B
    · obtain ⟨⟨he,hc⟩,hx⟩ := ha z.1 hz.1
      have ht := hc z.2 ⟨hz.2.1,hz.2.2.trans_eq he.symm⟩
      have hu := ht.tendsto.comp ((Joint.Round.limit z.2).mono_right
        (nhdsWithin_mono _ Ioi_subset_Ici_self))
      simpa only [indicator_of_mem hz,D,Function.uncurry,← hx,Function.comp_def,nextTime] using hu
    simp only [indicator_of_notMem hz]
    exact tendsto_const_nhds
  filter_upwards [hp] with w hw t ht
  have hz : (w,t) ∈ B := ⟨hw,ht.1,ht.2.trans_eq (ha w hw).1.1⟩
  exact indicator_of_mem hz _

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.full_subset
#print axioms StableHeat.Growth.Sampling.right_version

