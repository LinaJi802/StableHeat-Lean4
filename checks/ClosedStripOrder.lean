import checks.ProjectChangingLaw

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

open Manuscript.Mesh
open scoped Restart.Space
set_option synthInstance.maxSize 1024

def stripOrder (j : ℕ) := {z : MovingSample | z.2.1 j ≤ z.1 j}

lemma closed_strip_order (j : ℕ) : IsClosed (stripOrder j) :=
  isClosed_le ((continuous_apply j).comp continuous_snd.fst)
    ((continuous_apply j).comp continuous_fst)

lemma strip_order_before {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (ho : (ν : Measure ℝ) ≤ μ) (j : ℕ) :
    (movingLaw a d μ ν : Measure MovingSample) (stripOrder j) = 1 := by
  let X := pairSample (Cut.density a d μ) (Cut.density a d ν) Cloud.N
  have hm : Measurable X := pairSample_meas (Cut.predictable ..)
    (Cut.predictable ..) Counting.cloud_meas
  have hA := (closed_strip_order j).measurableSet
  change (base a).map X (stripOrder j) = 1
  rw [Measure.map_apply hm hA]
  apply (prob_compl_eq_zero_iff (hm hA)).mp
  apply (ae_iff (μ := base a) (p := fun w => X w ∈ stripOrder j)).mp
  filter_upwards [Cut.good ha hd μ,(regularized ha hd μ).finite j,
    (regularized ha hd ν).finite j] with w hw hu hv
  refine (Lp.coeFn_le (pack j (panel (Cut.density a d ν) w))
    (pack j (panel (Cut.density a d μ) w))).mp ?_
  filter_upwards [pack_coe hv,pack_coe hu] with z hz hy
  rw [hz,hy]
  exact hw.ordered_density (zero_lt_one.trans ha.1) hd.le ho z.1 z.2

theorem strip_order_limit (R : Run a μ D) (S : Run a ν D) {φ : ℕ → ℕ}
    (ho : ∀ n, (V n : Measure ℝ) ≤ U n)
    (hl : Tendsto (fun n => movingLaw a (D (φ n)) (U (φ n)) (V (φ n))) atTop
      (𝓝 (endLaw R S))) (j : ℕ) :
    ∀ᵐ w ∂Q a, stripSequence S.field w j ≤ stripSequence R.field w j := by
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl (closed_strip_order j)
  simp_rw [strip_order_before R.ha (R.hd _) (ho _),limsup_const] at he
  let X := pairSample R.field S.field (Cloud.N ∘ config a)
  have hm : Measurable X := pairSample_meas R.field_pred S.field_pred
    (Counting.cloud_meas.comp (preserves a).measurable)
  have hA := (closed_strip_order j).measurableSet
  change 1 ≤ (Q a).map X (stripOrder j) at he
  rw [Measure.map_apply hm hA] at he
  exact ae_iff.mpr ((prob_compl_eq_zero_iff (hm hA)).mpr (le_antisymm prob_le_one he))

end StableHeat.Joint

#print axioms StableHeat.Joint.closed_strip_order
#print axioms StableHeat.Joint.strip_order_before
#print axioms StableHeat.Joint.strip_order_limit

