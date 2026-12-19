import checks.SignedDensity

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

structure Shift (Q Q' : Measure Ω) (N : Noise a P ℱ) (T : ℝ)
    (ρ ρ' : Ω × Mark → ℝ≥0∞) (L L₀ : Track Ω) (I : Fee Ω) : Prop where
  balance : Balance N Q T ρ
  tilted : Balance N Q' T ρ'
  history : PastLaw Q Q' ℱ T (high L)
  mart : Process Q N T ρ L L₀ 0 I
  nn : ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) T, 0 ≤ L s w
  relative : ∀ᵐ q ∂roll Q a 0 T,
    (ρ q).toReal * I q = pastValue L₀ q * ((ρ' q).toReal - (ρ q).toReal)

lemma Trace.ac (hx : Trace Q ℱ T X X₀) (ha : Q' ≪ Q) : Trace Q' ℱ T X X₀ := by
  obtain ⟨B,hB⟩ := hx.bound
  exact ⟨⟨B,ha.ae_le hB⟩,hx.read,hx.past,ha.ae_le hx.right,ha.ae_le hx.left⟩

lemma Changes.ac (hx : Changes Q N T X X₀ J) (ha : Q' ≪ Q) :
    Changes Q' N T X X₀ J :=
  ⟨hx.mark,ha.ae_le hx.jumps⟩

/-- The drift adjustment uses the difference of the two compensators.
Neither of the two uncompensated jump integrals has to be integrable. -/
def revised (ρ ρ' : Ω × Mark → ℝ≥0∞) (D J : Fee Ω) (q : Ω × Mark) :=
  D q + ((ρ' q).toReal - (ρ q).toReal) * J q

lemma mark_rate (h : MarkTest ℱ ρ) : MarkReal ℱ (fun q => (ρ q).toReal) := by
  let _ := pred ℱ
  exact Measurable.ennreal_toReal h

namespace Shift
variable (S : Shift Q Q' N T ρ ρ' L L₀ I)
include S

lemma revised_meas (hd : MarkReal ℱ D) (hj : MarkReal ℱ J) :
    MarkReal ℱ (revised ρ ρ' D J) :=
  hd.add (((mark_rate S.tilted.meas).sub (mark_rate S.balance.meas)).mul hj)

lemma old_nn (hs : 0 ≤ s) (ht : t ≤ T) :
    0 ≤ᵐ[roll Q a s t] pastValue L₀ := by
  filter_upwards [roll_time Q a s t,roll_event S.nn a s t,
    roll_event S.mart.trace.left a s t] with q hq hn hl
  have hp := Ioc_subset_Ioc hs ht hq
  refine ge_of_tendsto (hl _ hp) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hp.1)]
    with r hr he
  exact hn r ⟨he,(show r < q.2.1 from hr).le.trans hp.2⟩

lemma relation (X₀ : Track Ω) (D J : Fee Ω) :
    productFee ρ L₀ X₀ 0 I D J =ᵐ[roll Q a 0 T]
      fun q => pastValue L₀ q * revised ρ ρ' D J q := by
  filter_upwards [S.relative] with q hq
  rw [productFee,Pi.zero_apply,← mul_assoc (ρ q).toReal,hq,revised]
  ring

end Shift

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.ac
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.revised_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.old_nn
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.relation

