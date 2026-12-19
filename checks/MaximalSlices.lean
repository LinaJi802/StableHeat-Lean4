import checks.FirstHitInequality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

def sliceValue (X Y : Ω → ℝ) (q : Ω × ℝ) :=
  if q.2 < X q.1 then q.2 - |Y q.1| else 0

def clipPeak (L : ℝ) (X : Ω → ℝ) (w : Ω) := min L (X w)

lemma slice_int (hm : Measurable X) (hi : Integrable Y P) (L : ℝ) :
    Integrable (sliceValue X Y) (P.prod (volume.restrict (Ioo (0:ℝ) L))) := by
  have hz : Integrable (fun t : ℝ => t) (volume.restrict (Ioo (0:ℝ) L)) :=
    continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh := ((hz.comp_snd P).sub (hi.abs.comp_fst _)).indicator
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  simpa only [indicator,Pi.sub_apply,mem_ofPred_eq,sliceValue] using! hh

lemma slice_level (hm : Measurable X) (hi : Integrable Y P)
    (h : v * P.real {w | v < X w} ≤ ∫ w in {w | v < X w}, |Y w| ∂P) :
    (∫ w, sliceValue X Y (w,v) ∂P) ≤ 0 := by
  have hs := measurableSet_lt (measurable_const (a := v)) hm
  have he : (fun w => sliceValue X Y (w,v)) = {w | v < X w}.indicator
      (fun w => v - |Y w|) := by ext w; simp [sliceValue,indicator_apply]
  rw [he,integral_indicator hs,integral_sub (integrable_const _) hi.abs.integrableOn,
    setIntegral_const,smul_eq_mul,mul_comm]
  exact sub_nonpos.mpr h

omit m in
lemma slice_path (Y : Ω → ℝ) (w) (hx : 0 ≤ X w) (hL : 0 ≤ L) :
    (∫ v in Ioo (0:ℝ) L, sliceValue X Y (w,v)) =
    clipPeak L X w ^ 2 / 2 - |Y w| * clipPeak L X w := by
  have he : (fun v => sliceValue X Y (w,v)) =
      (Iio (X w)).indicator (fun v => v - |Y w|) := by
    ext v
    simp [sliceValue,indicator_apply]
  have hs : Iio (X w) ∩ Ioo (0:ℝ) L = Ioo 0 (clipPeak L X w) := by
    ext v
    simp [clipPeak,lt_min_iff,and_comm,and_left_comm,and_assoc]
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (show 0 ≤ clipPeak L X w from le_min hL hx),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.slice_int
#print axioms Manuscript.Mesh.slice_level
#print axioms Manuscript.Mesh.slice_path

