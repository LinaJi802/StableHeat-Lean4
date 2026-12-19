import checks.ContinuityOfRecentering

noncomputable section
namespace StableHeat.Spatial
open Set Real Filter Topology Function MeasureTheory ProbabilityTheory
open Poisson SPDE
open Cut (recenter recenter_mass recenter_eval recenter_lim recenter_ne)
open scoped ENNReal NNReal
variable {a s t r x y z b d ξ : ℝ} {μ ν : SPDE.State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω} {X Y : SPDE.Path Ω}
  {D : Poisson.Field Ω} {f : Mark → ℝ} {φ : ℝ → ℝ} {M V : Ω → ℝ} {positive : Prop}

def shift (x : ℝ) : Mark ≃ᵐ Mark where
  toFun p := (p.1,p.2.1 - x,p.2.2)
  invFun p := (p.1,p.2.1 + x,p.2.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  measurable_toFun := measurable_fst.prodMk ((measurable_snd.fst.sub measurable_const).prodMk measurable_snd.snd)
  measurable_invFun := measurable_fst.prodMk ((measurable_snd.fst.add measurable_const).prodMk measurable_snd.snd)

lemma back (x : ℝ) (p : Mark) : shift (-x) (shift x p) = p := by
  simp [shift]

lemma preserves (a x) : MeasurePreserving (shift x) (intensity a) (intensity a) :=
  (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ)))).prod
    ((measurePreserving_sub_right volume x).prod (MeasurePreserving.id (nu a)))

lemma integral_shift (a x) (f : Mark → ℝ) :
    (∫ p, f (shift x p) ∂intensity a) = ∫ p, f p ∂intensity a :=
  (preserves a x).integral_comp (shift x).measurableEmbedding f

lemma shift_test (h : Slab a s t f) (x : ℝ) :
    Slab a s t (f ∘ shift x) := by
  obtain ⟨C,hC⟩ := h.size
  refine ⟨h.meas.comp (shift x).measurable,⟨C,fun p => hC _⟩,fun p hp => h.time _ hp,?_⟩
  have he : MeasurableSet (support f) := h.meas (measurableSet_singleton 0).compl
  exact ((preserves a x).measure_preimage he.nullMeasurableSet).trans_lt h.finite

def shiftPoints (x : ℝ) (M : Ω → Measure Mark) (w : Ω) := (M w).map (shift x)

omit m in
lemma raw_shift (x) (M : Ω → Measure Mark) (h : Measurable f) :
    raw (shiftPoints x M) f = raw M (f ∘ shift x) := by
  funext w
  exact integral_map (shift x).measurable.aemeasurable h.aestronglyMeasurable

end StableHeat.Spatial

#print axioms StableHeat.Spatial.back
#print axioms StableHeat.Spatial.preserves
#print axioms StableHeat.Spatial.integral_shift
#print axioms StableHeat.Spatial.shift_test
#print axioms StableHeat.Spatial.raw_shift

