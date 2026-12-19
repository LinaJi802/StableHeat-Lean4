import checks.MaximalSlices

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

def CrossBound (P : Measure Ω) (X Y : Ω → ℝ) :=
  ∀ v > 0, v * P.real {w | v < X w} ≤ ∫ w in {w | v < X w}, |Y w| ∂P

def sliceSum (L : ℝ) (X Y : Ω → ℝ) (w : Ω) :=
  ∫ v in Ioo (0:ℝ) L, sliceValue X Y (w,v)

lemma slice_mean (hm : Measurable X) (hi : Integrable Y P) (h : CrossBound P X Y) (L) :
    (∫ w, sliceSum L X Y w ∂P) ≤ 0 := by
  have hh := slice_int hm hi L
  unfold sliceSum
  rw [← integral_prod _ hh,integral_prod_symm _ hh]
  exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hv => slice_level hm hi (h _ hv.1))

omit m in
lemma clip_le (Y : Ω → ℝ) (w) (hx : 0 ≤ X w) (hL : 0 ≤ L) :
    clipPeak L X w ^ 2 ≤ 4*(Y w ^ 2 + sliceSum L X Y w) := by
  rw [sliceSum,slice_path Y w hx hL]
  nlinarith [sq_nonneg (clipPeak L X w - 2*|Y w|),sq_abs (Y w)]

lemma clip_peak_int (hm : Measurable X) (hn : ∀ w, 0 ≤ X w) (hL : 0 ≤ L) :
    Integrable (fun w => clipPeak L X w ^ 2) P := by
  refine (integrable_const (L^2)).mono' (((measurable_const.min hm).pow_const 2).aestronglyMeasurable) ?_
  exact ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min hL (hn w)) (min_le_left _ _) _

lemma clipped_maximal (hm : Measurable X) (hn : ∀ w, 0 ≤ X w)
    (hi : MemLp Y 2 P) (h : CrossBound P X Y) (hL : 0 ≤ L) :
    Budget P (fun w => clipPeak L X w ^ 2) (4 * ∫ w, Y w ^ 2 ∂P) := by
  have ht := hi.integrable (by norm_num)
  have hh := clip_peak_int (P := P) hm hn hL
  have hs : Integrable (sliceSum L X Y) P := (slice_int hm ht L).integral_prod_left
  have hj : Integrable (fun w => Y w^2 + sliceSum L X Y w) P := hi.integrable_sq.add hs
  refine ⟨ae_of_all _ (fun _ => sq_nonneg _),hh,
    (integral_mono hh (hj.const_mul 4) (fun w => clip_le Y w (hn w) hL)).trans ?_⟩
  rw [integral_const_mul,integral_add hi.integrable_sq hs]
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (slice_mean hm ht h L)) (by norm_num)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.slice_mean
#print axioms Manuscript.Mesh.clip_le
#print axioms Manuscript.Mesh.clip_peak_int
#print axioms Manuscript.Mesh.clipped_maximal

