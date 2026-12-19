import checks.JointProjectionTracks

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

def movingLaw (a d : ℝ) (μ ν : State) :=
  push (base a) (pairSample (Cut.density a d μ) (Cut.density a d ν) Cloud.N)
    (pairSample_meas (Cut.predictable ..) (Cut.predictable ..) Counting.cloud_meas)

def endLaw (R : Run a μ D) (S : Run a ν D) :=
  push (Q a) (pairSample R.field S.field (Cloud.N ∘ config a))
    (pairSample_meas R.field_pred S.field_pred (Counting.cloud_meas.comp (preserves a).measurable))

theorem changing_law (R : Run a μ D) (S : Run a ν D)
    (h : Tendsto U atTop (𝓝 μ)) (k : Tendsto V atTop (𝓝 ν)) :
    Tendsto (fun n => movingLaw a (D n) (U n) (V n)) L (𝓝 (endLaw R S)) := by
  have hf := pairSample_meas R.pred_u S.pred_u (Counting.cloud_meas.comp (proj_spec a).meas)
  have he : endLaw R S =
      push (dist a) (pairSample R.u S.u (Cloud.N ∘ proj a)) hf := by
    apply Subtype.ext
    have hp := Poisson.completion_preserves (dist a)
    exact (Measure.map_map hf hp.measurable).symm.trans (congrArg (Measure.map _) hp.map_eq)
  rw [he]
  exact tracks_law (fun n => pairSample_meas (Cut.predictable ..) (Cut.predictable ..)
    Counting.cloud_meas) hf (tracks_two_fields R S h k)

theorem changing_subseq (R : Run a μ D) (S : Run a ν D)
    (h : Tendsto U atTop (𝓝 μ)) (k : Tendsto V atTop (𝓝 ν)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => movingLaw a (D (φ n)) (U (φ n)) (V (φ n)))
          atTop (𝓝 (endLaw R S)) :=
  ((changing_law R S h k).mapClusterPt.mono finer).tendsto_subseq

end StableHeat.Joint

#print axioms StableHeat.Joint.changing_law
#print axioms StableHeat.Joint.changing_subseq

