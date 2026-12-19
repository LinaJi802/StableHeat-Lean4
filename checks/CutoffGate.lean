import checks.ShiftCriterion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

structure Cutoff (ℱ : Filtration ℝ m) (T : ℝ) (τ : Ω → ℝ) : Prop where
  time : 0 ≤ T
  range : ∀ w, τ w ∈ Icc 0 T
  stop : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ))

def paidUntil (τ : Ω → ℝ) (J : Fee Ω) (q : Ω × Mark) :=
  if q.2.1 ≤ τ q.1 then J q else 0

namespace Cutoff

lemma le (h : Cutoff ℱ T τ) (s) : MeasurableSet[ℱ s] {w | τ w ≤ s} :=
  Joint.stop_le h.stop s

lemma lt (h : Cutoff ℱ T τ) (s) : MeasurableSet[ℱ s] {w | τ w < s} := by
  simpa only [WithTop.coe_lt_coe] using h.stop.measurableSet_lt s

lemma constant (h : s ∈ Icc (0:ℝ) T) (ℱ : Filtration ℝ m) :
    Cutoff ℱ T (fun _ => s) :=
  ⟨h.1.trans h.2, fun _ => h, isStoppingTime_const _ _⟩

lemma predictable (h : Cutoff ℱ T τ) :
    MeasurableSet[pred ℱ] {q : ℝ × Ω | q.1 ≤ τ q.2} := by
  let _ := pred ℱ
  have he : {q : ℝ × Ω | q.1 ≤ τ q.2} =
      (⋃ b : ℚ, Ioi (b : ℝ) ×ˢ {w | τ w ≤ b})ᶜ := by
    ext q
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,mem_prod,mem_Ioi]
    constructor
    · rintro hh ⟨b,hb,hb'⟩
      exact hb.not_ge (hh.trans hb')
    · intro hh
      by_contra! ht
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ht
      exact hh ⟨b,hb',hb.le⟩
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro b
  exact MeasurableSpace.measurableSet_generateFrom ⟨b,_,h.le b,rfl⟩

lemma mark (h : Cutoff ℱ T τ) (hJ : MarkReal ℱ J) :
    MarkReal ℱ (paidUntil τ J) := by
  let _ := pred ℱ
  exact Measurable.ite (measurable_fst h.predictable) hJ measurable_const

end Cutoff

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Cutoff.predictable
#print axioms StableHeat.Growth.Sampling.Quadratic.Cutoff.mark

