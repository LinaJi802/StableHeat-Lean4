import StableHeat.WeakLp.Peak

noncomputable section
namespace Manuscript.Mesh
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open StableHeat Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {I : ℝ → Ω → ℝ} {T t : ℝ}

omit m in
lemma peak_at {w : Ω} (hc : IsCadlag (fun t => I (max t 0) w))
    (ht : t ∈ Icc (0:ℝ) T) : |I t w| ≤ peak I T w := by
  have hb : BddAbove ((fun t => |I t w|) '' Icc 0 T) := by
    obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
      (isCompact_Icc (a := 0) (b := T))).exists_norm_le
    refine ⟨C,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    simpa only [max_eq_left hs.1,Real.norm_eq_abs] using hC _ ⟨s,hs,rfl⟩
  exact le_csSup hb ⟨t,ht,rfl⟩

end Manuscript.Mesh

#print axioms Manuscript.Mesh.peak_at

