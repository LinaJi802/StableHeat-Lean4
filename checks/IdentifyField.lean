import checks.LimitField

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]
variable {u : SPDE.Density Ω} {I : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma positiveReading (hp : PastField ℱ F) (hn : ∀ᵐ w ∂P, Positive (F w))
    (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    ∃ u, Reading P ℱ u F ∧ ∀ t w x, 0 ≤ u t w x := by
  obtain ⟨κ,_,hr⟩ := reading_limit hp hn hm hi
  let v : SPDE.Density Ω := fun t w x => max (selectedField κ F t w x) 0
  refine ⟨v,⟨?_,?_,hn⟩,fun _ _ _ => le_max_right _ _⟩
  · let _ := SPDE.pred ℱ
    exact hr.pred.max measurable_const
  filter_upwards [hr.represents,hn] with w hw hw'
  filter_upwards [hw,hw'] with z hz hz'
  change max (Joint.panel (selectedField κ F) w z) 0 = _
  rw [hz,max_eq_left hz']

omit [IsProbabilityMeasure P] in
lemma Reading.finite (hu : Reading P ℱ u F) :
    ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip T) :=
  hu.represents.mono fun _ hw => (L1.integrable_coeFn _).congr hw.symm

omit [IsProbabilityMeasure P] in
lemma Reading.mass (hu : Reading P ℱ u F) :
    (fun w => ‖F w‖) =ᵐ[P] fun w => ∫ z, Joint.panel u w z ∂strip T := by
  filter_upwards [hu.represents,hu.pos] with w hw hp
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((hw.and hp).mono fun _ h =>
    (Real.norm_of_nonneg h.2).trans h.1.symm)

theorem PairLaws.identify (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hp : PastField ℱ F) :
    ∃ u : SPDE.Density Ω, Represents P u F ∧ LimitField N μ T u := by
  have hb := h.norm_budget ha hT
  obtain ⟨u,hu,hn⟩ := positiveReading hp (h.positive ha) h.field_meas hb.int
  refine ⟨u,hu.represents,hu.pred,hn,hu.finite,hb.transfer hu.mass,?_⟩
  intro φ hφ
  obtain ⟨I,hi⟩ := (two_processes N ha hT hφ.meas (HalfLine.supNorm_bound hφ) hu hb).1
  exact ⟨I,h.equation ha hT hp hu hφ hi⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.positiveReading
#print axioms Manuscript.Mesh.Reading.finite
#print axioms Manuscript.Mesh.Reading.mass
#print axioms Manuscript.Mesh.PairLaws.identify

