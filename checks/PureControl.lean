import checks.SavedMesh

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}
variable {H : ℝ → Set Ω} {k : ℝ} {I : Fee Ω}

/-- Partition expectations converge to the expected sum of the actual jumps. -/
structure PureControl (P : Measure Ω) (N : Noise a P ℱ) (s t : ℝ) (W : Ω → ℝ)
    (G : Edges Ω) (J : Fee Ω) : Prop where
  meas : ∀ l r, s ≤ l → l ≤ r → r ≤ t → Measurable (fun w => G w l r)
  nonneg : ∀ w l r, 0 ≤ G w l r
  int : Integrable J (roll P a s t)
  law : Claim P N W s t G J (bill P a s t W J)

omit [IsProbabilityMeasure P] in
lemma PureControl.add (h : PureControl P N s t W F I) (g : PureControl P N s t W G J)
    (hw : Weight ℱ P s W) :
    PureControl P N s t W (fun w l r => F w l r + G w l r) (fun z => I z + J z) := by
  refine ⟨fun l r hl he hr => (h.meas _ _ hl he hr).add (g.meas _ _ hl he hr),
    fun w l r => add_nonneg (h.nonneg w l r) (g.nonneg w l r),h.int.add g.int,?_⟩
  rw [bill_add hw h.int g.int]
  exact h.law.add g.law

omit [IsProbabilityMeasure P] in
lemma PureControl.scale (h : PureControl P N s t W G J) (hc : 0 ≤ c) :
    PureControl P N s t W (fun w l r => c * G w l r) (fun z => c * J z) := by
  refine ⟨fun l r hl he hr => measurable_const.mul (h.meas _ _ hl he hr),
    fun w l r => mul_nonneg hc (h.nonneg w l r),h.int.const_mul c,?_⟩
  rw [bill_scale]
  exact h.law.scale c

lemma square_control {D' J' : Fee Ω} (h : Process P N t 1 U V D' J')
    (hs : 0 ≤ s) (hst : s ≤ t) (hw : Weight ℱ P s W) :
    PureControl P N s t W (sqEdge U) (fun z => J' z ^ 2) := by
  have he : Quadratic.bracket (1 : Ω × Mark → ℝ≥0∞) J' = fun z => J' z ^ 2 := by
    funext z
    simp [Quadratic.bracket,impulse]
  have hh := h.quadratic hs hst le_rfl hw
  have hi := h.cost hs le_rfl
  rw [he] at hh hi
  refine ⟨?_,fun _ _ _ => sq_nonneg _,hi,hh⟩
  intro l r hl he hr
  exact (((h.trace.weight ⟨(hs.trans hl).trans he,hr⟩).meas.sub
    (h.trace.weight ⟨hs.trans hl,he.trans hr⟩).meas)).pow_const 2

end Details

end Manuscript

#print axioms Manuscript.Details.PureControl.add
#print axioms Manuscript.Details.PureControl.scale
#print axioms Manuscript.Details.square_control

