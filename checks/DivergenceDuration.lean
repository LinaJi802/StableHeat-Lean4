import checks.SignedAreaProbability

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

lemma positive_duration [IsProbabilityMeasure P] {X Y : SPDE.Path Ω}
    (hx : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hy : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hξ : 0 < ξ)
    (hg : ξ ≤ P.real {w | ξ ≤ |Area.area X w - Area.area Y w|}) :
    0 < ∫ s in Icc (1:ℝ) 3, P.real {w | X s w ≠ Y s w} := by
  let f := fun s => P.real {w | X s w ≠ Y s w}
  have hm := state_equal hx hy
  have hf : Measurable f := (measurable_measure_prodMk_right (μ := P) hm.compl).ennreal_toReal
  have hn : 0 ≤ f := fun _ => measureReal_nonneg
  have hi : Integrable f (volume.restrict (Icc (1:ℝ) 3)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn s)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine lt_of_le_of_ne (integral_nonneg hn) fun he => ?_
  have he' := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  have ha : ∀ᵐ w ∂P, ∀ᵐ s ∂volume.restrict (Icc (1:ℝ) 3), X s w = Y s w := by
    refine (Measure.ae_ae_comm hm).mpr ?_
    filter_upwards [he'] with s hs
    exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs)
  have h₀ : P.real {w | ξ ≤ |Area.area X w - Area.area Y w|} = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr ?_
    apply measure_mono_null _ (ae_iff.mp ha)
    intro w hw hh
    have hs : Area.area X w = Area.area Y w :=
      integral_congr_ae (hh.mono fun _ ht => congrArg mass ht)
    have hx : ξ ≤ |Area.area X w - Area.area Y w| := hw
    rw [hs,sub_self,abs_zero] at hx
    exact hξ.not_ge hx
  exact hξ.not_ge (hg.trans_eq h₀)

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.positive_duration

