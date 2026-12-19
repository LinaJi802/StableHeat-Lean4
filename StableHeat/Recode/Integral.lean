import StableHeat.Approx.Raw
import StableHeat.Solution

/-! Transport through adapted measure-preserving maps carrying the same Poisson random measure. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

open SPDE
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} {ℱ' : Filtration ℝ m'}
  {N : Noise a P ℱ} {N' : Noise a P' ℱ'} {j : Ω → Ω'} {b : Prop}
  {G : Poisson.Field Ω'} {X : Ω' → ℝ} {u : Density Ω'}

lemma pred_pull (h : ∀ t, Measurable[ℱ t,ℱ' t] j) :
    Measurable[pred ℱ,pred ℱ'] (fun w : ℝ × Ω => (w.1,j w.2)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨t,A,hA,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨t,j ⁻¹' A,h t hA,rfl⟩

lemma predictable_pull (h : ∀ t, Measurable[ℱ t,ℱ' t] j)
    (hu : Predictable ℱ' u) : Predictable ℱ (fun t ω => u t (j ω)) :=
  Measurable.comp hu ((pred_pull h).prodMap (measurable_id' (α := ℝ)))

lemma integral_pull [SFinite P] [SFinite P'] (h : MeasurePreserving j P P') (hj : ∀ r, Measurable[ℱ r,ℱ' r] j)
    (hn : N'.N ∘ j =ᵐ[P] N.N) (hi : IsIntegral N' b s t G X) :
    IsIntegral N b s t (G ∘ j) (X ∘ j) := by
  obtain ⟨e⟩ := hi
  choose Y V he using fun n =>
    ((e.simple n).plan.pull hj).realize_sign N (b := b)
      (fun hb w => ((e.simple n).properties (j w)).2.1 hb)
  have hY (n) : ∀ᵐ w ∂P, Y n w = e.Y n (j w) := by
    filter_upwards [(he n).ordinary,h.quasiMeasurePreserving.ae (e.simple n).ordinary,hn]
      with w hw hv hn'
    rw [hw.2.2,hv.2.2,show N'.N (j w) = N.N w from hn']
    rfl
  have hh := h.prod (MeasurePreserving.id (intensity a))
  refine ⟨⟨_,_,_,he,hh.quasiMeasurePreserving.ae e.fieldLimit,?_,?_,?_⟩⟩
  · obtain ⟨B,hB,hb⟩ := e.fieldDom
    exact ⟨_,hh.integrable_comp_of_integrable hB,fun n =>
      hh.quasiMeasurePreserving.ae (hb n)⟩
  · filter_upwards [h.quasiMeasurePreserving.ae e.limit,ae_all_iff.mpr hY] with w hw hy
    exact hw.congr' (.of_forall fun n => (hy n).symm)
  · obtain ⟨B,hB,hb⟩ := e.dom
    refine ⟨_,h.integrable_comp_of_integrable hB,fun n => ?_⟩
    filter_upwards [h.quasiMeasurePreserving.ae (hb n),hY n] with w hw hy
    rw [hy]
    exact hw

end StableHeat.Counting

