import checks.VagueAssembly

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
open scoped BoundedContinuousFunction
variable {f : TestFamily positiveSize}

def enclose (ν : Measure StableHeat.Mark) : Packets := by
  refine ⟨fun n => Restart.piece (markSlice n) ν,fun n => ?_⟩
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero]
  by_cases h : ν (markSlice n) < ∞
  · rw [Restart.piece_eq h]
    exact ae_iff.mp ((ae_restrict_mem (μ := ν) (markSlice_meas n)).mono
      fun _ hp => subset_closure hp)
  · have he : (Restart.piece (markSlice n) ν : Measure StableHeat.Mark) = 0 := by
      simp only [Restart.piece,ite_eq_right h]
      rfl
    rw [he,FunLike.coe_zero,Pi.zero_apply]

lemma enclose_meas : Measurable enclose :=
  (Measurable.of_eval (f := fun ν i => Restart.piece (markSlice i) ν)
    fun i => Restart.mpiece (markSlice_meas i)).subtype_mk

lemma enclose_unpack (hr : ∀ᵐ p ∂ν, p ∈ positiveSize) (hf : FiniteInside positiveSize ν) :
    unpack (enclose ν) = ν := by
  have hm (i) : ν (markSlice i) < ∞ := (measure_mono (disjointed_subset _ _)).trans_lt
    (hf _ (markBox_compact i) (markBox_inside i))
  change Measure.sum (fun i => (Restart.piece (markSlice i) ν : Measure StableHeat.Mark)) = ν
  simp only [Restart.piece_eq (hm _)]
  rw [← Measure.restrict_iUnion (show Pairwise (Disjoint on markSlice) from disjoint_disjointed _)
    markSlice_meas,markSlice,iUnion_disjointed,markBox_cover,Measure.restrict_eq_self_of_ae_mem hr]

theorem rain_enclosed {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {a : ℝ} (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) : ∀ᵐ w ∂P, unpack (enclose (R.N w)) = R.N w := by
  filter_upwards [R.support,noise_finite R.toNoise ha] with w hw hf
  exact enclose_unpack (hw.mono fun _ h => h.2) hf

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.enclose_meas
#print axioms Manuscript.Mesh.enclose_unpack
#print axioms Manuscript.Mesh.rain_enclosed

