import StableHeat.Counting.Equivalence
import StableHeat.Shift.Bins

/-! Reconstructing the finite Poisson bins from an arbitrary given random measure. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud (World base flow noise bins mbins)
variable [IsProbabilityMeasure P]

lemma decode (a) : bins a ∘ Cloud.N =ᵐ[base a] id := by
  filter_upwards [Cloud.proper_bins a] with w hw
  funext i
  apply FiniteMeasure.toMeasure_injective
  change (bins a (Cloud.N w) i : Measure Mark) = w i
  have hi : Cloud.N w (Cloud.area (intensity a) i) < ∞ := by
    rw [← Measure.restrict_apply_univ,hw i]
    exact measure_lt_top _ _
  rw [Cloud.bin_eq hi,hw i]

lemma bins_law (a) : MeasurePreserving (bins a) (shared a) (base a) := by
  refine ⟨mbins _,?_⟩
  rw [shared,Measure.map_map (mbins _) cloud_meas,Measure.map_congr (decode a),Measure.map_id]

def completeAs {E : Type*} [MeasurableSpace E] (Q : Measure E) (X : Ω → E) : Ω → Aug Q := X

omit [IsProbabilityMeasure P] in
lemma complete_map {E : Type*} [MeasurableSpace E] {Q : Measure E} {X : Ω → E}
    (hX : MeasurePreserving X P Q) [P.IsComplete] :
    MeasurePreserving (completeAs Q X) P Q.completion := by
  have hm : Measurable (completeAs Q X) := by
    intro S hS
    have hh : NullMeasurableSet (α := E) S Q := hS
    exact (hh.preimage hX.quasiMeasurePreserving).measurable_of_complete
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  exact hX.measure_preimage (show NullMeasurableSet (α := E) S Q from hS)

namespace Rain
variable (R : Rain a P ℱ)

def config (ω : Ω) : World := bins a (R.N ω)

lemma config_law : MeasurePreserving R.config P (base a) :=
  (bins_law a).comp ⟨R.measurable,R.shared_law⟩

lemma reads : Cloud.N ∘ R.config =ᵐ[P] R.N := by
  have h : MeasurePreserving R.N P (shared a) := ⟨R.measurable,R.shared_law⟩
  have hi : ∀ᵐ ν ∂shared a, ∀ i, ν (Cloud.area (intensity a) i) < ∞ := by
    refine ae_all_iff.mpr fun i => ?_
    rw [shared,ae_map_iff cloud_meas.aemeasurable
      (measurableSet_lt (Measure.measurable_coe (Cloud.marea _ _)) measurable_const)]
    exact Cloud.finite_count (intensity a) (Cloud.marea _ _) (by
      simpa only [Cloud.part,Measure.restrict_apply_univ] using
        measure_lt_top (Cloud.part (intensity a) i) univ)
  filter_upwards [h.quasiMeasurePreserving.ae hi] with ω hw
  exact Cloud.bins_N hw

def sample (ω : Ω) : Aug (base a) := R.config ω

lemma sample_law : MeasurePreserving R.sample P (base a).completion := by
  let _ := R.complete
  let _ := Filtration.IsComplete.isComplete_measure (μ := P) ℱ
  exact complete_map R.config_law

lemma same : (noise a).N ∘ R.sample =ᵐ[P] R.toNoise.N := R.reads

end Rain

end StableHeat.Counting

