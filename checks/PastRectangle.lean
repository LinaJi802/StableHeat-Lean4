import checks.NoiseRestriction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ D : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [MeasurableSpace D] {P : Measure Ω} {Q : Measure Δ}
  {U : Ω → D} {W : Ω → Measure StableHeat.Mark} {U' : Δ → D} {W' : Δ → Measure StableHeat.Mark}
  {C G : Set (Measure StableHeat.Mark)} {s t : ℝ} {a : ℝ}

lemma early_borel (s) : Measurable (early s) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [early,Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter (measurable_fst measurableSet_Ioc))

def splitAtTime (s : ℝ) (P : Measure Ω) (U : Ω → D) (W : Ω → Measure StableHeat.Mark) :=
  IndepFun (fun w => (U w,early s (W w))) (later s ∘ W) P

lemma split_iff [IsFiniteMeasure P] (hu : Measurable U) (hw : Measurable W) (s) :
    splitAtTime s P U W ↔ ∀ C G : Set (Measure StableHeat.Mark),
      MeasurableSet C → MeasurableSet G →
      (P.restrict (W ⁻¹' ((early s ⁻¹' C) ∩ (later s ⁻¹' G)))).map U =
      P (W ⁻¹' (later s ⁻¹' G)) • (P.restrict (W ⁻¹' (early s ⁻¹' C))).map U := by
  let X := fun w => (U w,early s (W w))
  have hx : Measurable X := hu.prodMk ((early_borel s).comp hw)
  have he {C : Set (Measure StableHeat.Mark)} {B : Set D} :
      X ⁻¹' (B ×ˢ C) = U ⁻¹' B ∩ W ⁻¹' (early s ⁻¹' C) := rfl
  change Indep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap (later s ∘ W) inferInstance) P ↔ _
  have hrev (M L : MeasurableSpace Ω) : Indep M L P ↔ Indep L M P :=
    ⟨Indep.symm,Indep.symm⟩
  rw [hrev,indep_law _ hx]
  constructor
  · intro h C G hc hg
    have hr := h ((later s ∘ W) ⁻¹' G) (MeasurableSpace.measurableSet_comap.mpr ⟨G,hg,rfl⟩)
    ext B hb
    have hh := congrArg (fun q : Measure (D × Measure StableHeat.Mark) => q (B ×ˢ C)) hr
    rw [Measure.map_apply hx (hb.prod hc),Measure.restrict_apply (hx (hb.prod hc)),
      smul_apply,Measure.map_apply hx (hb.prod hc),he,inter_assoc] at hh
    rw [Measure.map_apply hu hb,Measure.restrict_apply (hu hb),smul_apply,
      Measure.map_apply hu hb,Measure.restrict_apply (hu hb),preimage_inter]
    exact hh
  · intro h A ha
    obtain ⟨G,hg,rfl⟩ := MeasurableSpace.measurableSet_comap.mp ha
    apply Measure.ext_prod
    intro B C hb hc
    have hh := congrArg (fun q : Measure D => q B) (h C G hc hg)
    rw [Measure.map_apply hu hb,Measure.restrict_apply (hu hb),smul_apply,
      Measure.map_apply hu hb,Measure.restrict_apply (hu hb),preimage_inter] at hh
    rw [Measure.map_apply hx (hb.prod hc),Measure.restrict_apply (hx (hb.prod hc)),
      smul_apply,Measure.map_apply hx (hb.prod hc),he,inter_assoc]
    exact hh

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.early_borel
#print axioms Manuscript.Mesh.split_iff

