import checks.StrongForMovingStates
import checks.AmbientSamples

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

/-- A fixed measurable observation of the common driver survives joint extraction. -/
theorem tracks_noise {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {g : World → E} (hg : Measurable g) (a : ℝ) :
    Tracks (base a) (fun _ => g) (g ∘ proj a) := by
  obtain ⟨b,hb,_,hu⟩ := TopologicalSpace.exists_countable_basis E
  let := hb.to_subtype
  filter_upwards [ae_all_iff.mpr fun i : ↥b =>
    (proj_spec a).event (hg (hu.isOpen i.property).measurableSet)] with w hw
  intro A hA
  obtain ⟨B,hB,hwB,hs⟩ := hu.mem_nhds_iff.mp hA
  have hh : w ∈ diag (g ⁻¹' B) := (hw ⟨B,hB⟩).mp hwB
  exact Filter.Eventually.mono (show ∀ᶠ n in L, g (w.get n) ∈ B from hh) (fun _ => @hs _)

def stripSequence {Ω : Type*} (u : Density Ω) (w : Ω) : SequenceFields :=
  fun n => pack n (panel u w)

lemma stripSequence_meas {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m}
    {u : Density Ω} (hu : Predictable ℱ u) : Measurable (stripSequence u) :=
  Measurable.of_eval (fun n => pack_meas n (mpanel hu))

theorem Run.tracks_sequence (R : Run a μ D) (h : Tendsto U atTop (𝓝 μ)) :
    Tracks (base a) (fun n => stripSequence (Cut.density a (D n) (U n))) (stripSequence R.u) := by
  filter_upwards [ae_all_iff.mpr fun i : ℕ => tracks_pack (R.strong_varying h i)] with w hw
  exact tendsto_pi_nhds.mpr hw

abbrev MovingSample := SequenceFields × SequenceFields × Packets

def pairSample {Ω : Type*} (u v : Density Ω) (N : Ω → Measure Mark) (w : Ω) : MovingSample :=
  (stripSequence u w,stripSequence v w,enclose (N w))

lemma pairSample_meas {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m}
    {u v : Density Ω} (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    {N : Ω → Measure Mark} (hn : Measurable N) : Measurable (pairSample u v N) :=
  (stripSequence_meas hu).prodMk ((stripSequence_meas hv).prodMk (enclose_meas.comp hn))

theorem tracks_two_fields (R : Run a μ D) (S : Run a ν D)
    (h : Tendsto U atTop (𝓝 μ)) (k : Tendsto V atTop (𝓝 ν)) :
    Tracks (base a) (fun n => pairSample (Cut.density a (D n) (U n))
      (Cut.density a (D n) (V n)) Cloud.N) (pairSample R.u S.u (Cloud.N ∘ proj a)) :=
  (R.tracks_sequence h).pair ((S.tracks_sequence k).pair
    (tracks_noise (enclose_meas.comp Counting.cloud_meas) a))

end StableHeat.Joint

#print axioms StableHeat.Joint.tracks_noise
#print axioms StableHeat.Joint.stripSequence_meas
#print axioms StableHeat.Joint.Run.tracks_sequence
#print axioms StableHeat.Joint.pairSample_meas
#print axioms StableHeat.Joint.tracks_two_fields

