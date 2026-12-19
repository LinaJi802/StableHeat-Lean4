import checks.JointPastIndependence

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

abbrev Past := PairFields × Measure StableHeat.Mark

def partialRecord (s : ℝ) (z : Space) : Past := (both s z,early s (marks z))

def truncate (s : ℝ) (z : Past) : Past :=
  ((fun i => pastView s (z.1.1 i),fun i => pastView s (z.1.2 i)),early s z.2)

lemma partial_meas (s) : Measurable (partialRecord s) :=
  (both_meas s).prodMk ((early_borel s).comp vague.measurable)

lemma truncate_meas (s) : Measurable (truncate s) :=
  ((views_meas (A := fun i (z : Past) => z.1.1 i) s
    (fun i => (measurable_pi_apply i).comp measurable_fst.fst)).prodMk
    (views_meas (A := fun i (z : Past) => z.1.2 i) s
    (fun i => (measurable_pi_apply i).comp measurable_fst.snd))).prodMk
    ((early_borel s).comp measurable_snd)

lemma shorten_pair (hst : s ≤ t) (z : Space) :
    truncate s (partialRecord t z) = partialRecord s z :=
  Prod.ext (Prod.ext (funext fun i => view_view hst (first i z))
    (funext fun i => view_view hst (second i z))) (early_early hst _)

def history : Filtration ℝ (inferInstance : MeasurableSpace Space) where
  seq t := MeasurableSpace.comap (partialRecord (max 0 t)) inferInstance
  mono' := by
    intro s t hst
    let M := MeasurableSpace.comap (partialRecord (max 0 t)) inferInstance
    have hm : Measurable[M] (partialRecord (max 0 t)) := measurable_iff_comap_le.mpr le_rfl
    have he : partialRecord (max 0 s) = truncate (max 0 s) ∘ partialRecord (max 0 t) :=
      funext fun x => (shorten_pair (max_le_max le_rfl hst) x).symm
    change MeasurableSpace.comap (partialRecord (max 0 s)) _ ≤ M
    rw [he]
    exact ((truncate_meas _).comp hm).comap_le
  le' t := (partial_meas _).comap_le

lemma history_eq (hs : 0 ≤ s) :
    history s = MeasurableSpace.comap (partialRecord s) inferInstance := by
  change MeasurableSpace.comap (partialRecord (max 0 s)) _ = _
  rw [max_eq_right hs]

lemma visible_past (hs : 0 ≤ s) : Measurable[history s] (partialRecord s) :=
  measurable_iff_comap_le.mpr (history_eq hs).ge

def usual (ρ : ProbabilityMeasure Space) :=
  augment (ρ : Measure Space) history.rightCont

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}

lemma CoupledLaw.free (h : CoupledLaw R μ δ η ρ) (s) (hs : 0 ≤ s) :
    Indep (history s) (future s marks) (ρ : Measure Space) := by
  rw [history_eq hs]
  exact h.independent s hs

def CoupledLaw.common (h : CoupledLaw R μ δ η ρ) :
    Noise a (ρ : Measure Space).completion (usual ρ) :=
  (rainOfSplit vague.measurable h.noise (fun _ hs => (visible_past hs).snd) h.free).toNoise

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.shorten_pair
#print axioms Manuscript.Mesh.Coupled.history_eq
#print axioms Manuscript.Mesh.Coupled.visible_past
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.free
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.common

