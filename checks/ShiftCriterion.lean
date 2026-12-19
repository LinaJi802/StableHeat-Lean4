import checks.MarkIdentity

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

theorem Shift.of_ratio [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (Lw : PastLaw Q Q' ℱ T (high L))
    (hl : Process Q N T ρ L L₀ 0 I) (hb : MarkTest ℱ ρ') (hf : ∀ q, ρ' q ≠ ∞)
    (hn : ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) T, 0 ≤ L s w)
    (hp : ∀ᵐ w ∂Q, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 T → L p.1 w = L₀ p.1 w)
    (hj : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      L p.1 w = L₀ p.1 w * (ρ' (w,p)).toReal) :
    Shift Q Q' N T ρ (ρ' * ρ) L L₀ I := by
  refine ⟨C₀,?_,Lw,hl,hn,jump_relation C₀ hl hb hj⟩
  apply C₀.transfer Lw hl.trace.past.mark.ofReal hb
  · filter_upwards [hp] with w hw
    filter_upwards [hw] with p he hs
    simp only [high,pastValue,he hs]
  · filter_upwards [hj,C₀.ac.ae_le N.simple_marks] with w hw he
    filter_upwards [he] with p hp hs
    rw [high,hw _ hs (hp.2.1.trans_ne one_ne_zero),ENNReal.ofReal_mul'
      ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf (w,p))]
    rfl

lemma base_shift [IsProbabilityMeasure P] (N : Noise a P ℱ)
    (Lw : PastLaw P Q ℱ T (high L)) (hl : Process P N T 1 L L₀ 0 I)
    (hb : MarkTest ℱ ρ) (hf : ∀ q, ρ q ≠ ∞)
    (hn : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, 0 ≤ L s w)
    (hp : ∀ᵐ w ∂P, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 T → L p.1 w = L₀ p.1 w)
    (hj : ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      L p.1 w = L₀ p.1 w * (ρ (w,p)).toReal) :
    Shift P Q N T 1 ρ L L₀ I := by
  simpa only [mul_one] using Shift.of_ratio (first_balance N Lw.time) Lw hl hb hf hn hp hj

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.of_ratio
#print axioms StableHeat.Growth.Sampling.Quadratic.base_shift

