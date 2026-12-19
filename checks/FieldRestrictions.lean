import checks.NoiseReconstruction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω}
  {a s t T : ℝ} {W : Ω → Measure StableHeat.Mark} {A : ∀ n : ℕ, Ω → Lone n}
  {b : ℕ → ℝ}

lemma view_contraction (s T) : LipschitzWith 1 (pastView (T := T) s) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≤ s} := measurableSet_le measurable_fst measurable_const
  rw [pastView,pastView,pack_dist ((L1.integrable_coeFn X).indicator hm)
    ((L1.integrable_coeFn Y).indicator hm),NNReal.coe_one,one_mul,distance_formula]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ≤ s <;> simp [hz]

lemma view_view (hst : s ≤ t) (X : Lone T) :
    pastView s (pastView t X) = pastView s X := by
  apply Lp.ext
  refine (pastView_ae _ _).trans (EventuallyEq.trans ?_ (pastView_ae _ _).symm)
  filter_upwards [pastView_ae t X] with z hz
  by_cases he : z.1 ≤ s
  · simp [hz,he,he.trans hst]
  · simp [he]

lemma early_early (hst : s ≤ t) (ν : Measure StableHeat.Mark) :
    early s (early t ν) = early s ν := by
  rw [early,early,Measure.restrict_restrict (show MeasurableSet {p : StableHeat.Mark | p.1 ∈ Ioc 0 s} from
    measurable_fst measurableSet_Ioc)]
  have h : {p : StableHeat.Mark | p.1 ∈ Ioc 0 s} ⊆ {p : StableHeat.Mark | p.1 ∈ Ioc 0 t} :=
    fun _ hp => Ioc_subset_Ioc_right hst hp
  rw [inter_eq_self_of_subset_left h]
  rfl

def views (s : ℝ) (A : ∀ n : ℕ, Ω → Lone n) (w : Ω) : SequenceFields :=
  fun i => pastView s (A i w)

lemma views_meas (s) (ha : ∀ i, Measurable (A i)) : Measurable (views s A) :=
  Measurable.of_eval fun i => (view_contraction s _).continuous.measurable.comp (ha i)

omit m in
lemma views_cont [TopologicalSpace Ω] (s) (ha : ∀ i, Continuous (A i)) : Continuous (views s A) :=
  continuous_pi fun i => (view_contraction s _).continuous.comp (ha i)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.view_contraction
#print axioms Manuscript.Mesh.view_view
#print axioms Manuscript.Mesh.early_early
#print axioms Manuscript.Mesh.views_cont

