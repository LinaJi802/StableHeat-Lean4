import checks.ClockMean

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

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {D' E' I' K' : Fee Ω}
  [IsProbabilityMeasure P] [IsFiniteMeasure Q]
  (hx : StoppedLaw Q N T ρ τ X X₀ D J)
  (hy : StoppedLaw Q N T ρ τ Y Y₀ E K)
  (C₀ : Balance N Q T ρ)

include hx hy C₀ in
lemma StoppedLaw.affine (c d : ℝ) :
    StoppedLaw Q N T ρ τ (mix c d X Y) (mix c d X₀ Y₀)
      (mixFee c d D E) (mixFee c d J K) := by
  obtain ⟨U,U₀,D',I,h⟩ := hx.model
  obtain ⟨V,V₀,E',I',g⟩ := hy.model
  refine ⟨hx.cut,?_,?_,?_,_,_,_,_,h.law.affine g.law C₀ c d,?_,?_,?_,?_⟩
  · exact (measurable_const.mul hx.past).add (measurable_const.mul hy.past)
  · exact (((MarkReal.const ℱ c).mul hx.mark).add ((MarkReal.const ℱ d).mul hy.mark))
  · filter_upwards [hx.jumps,hy.jumps] with w hu hv p hp hn
    rw [mixFee,← hu p hp hn,← hv p hp hn,mix,mix]
    ring
  · filter_upwards [h.current,g.current] with w hu hv r hr
    rw [mix,mix,hu r hr,hv r hr]
  · filter_upwards [h.prior,g.prior] with w hu hv r hr
    rw [mix,mix,hu r hr,hv r hr]
  · filter_upwards [h.quiet,g.quiet] with w hu hv r hr h₀
    obtain ⟨h₁,h₂⟩ := hu r hr h₀
    obtain ⟨h₃,h₄⟩ := hv r hr h₀
    simp only [mix,h₁,h₂,h₃,h₄,and_self]
  filter_upwards [h.offset,g.offset] with q hu hv hq
  simp only [mixFee,← hu hq,← hv hq,impulse]
  ring

omit [IsProbabilityMeasure P] [IsFiniteMeasure Q] in
lemma Comparison.past_roll (g : Comparison Q N T ρ τ X X₀ D U U₀ E I) :
    ∀ᵐ q ∂roll Q a 0 T, q.2.1 ≤ τ q.1 → pastValue U₀ q = pastValue X₀ q := by
  filter_upwards [roll_time Q a 0 T,Measure.quasiMeasurePreserving_fst.ae g.prior]
    with q ht hh hq
  exact hh q.2.1 ⟨ht.1,hq⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.affine
#print axioms StableHeat.Growth.Sampling.Quadratic.Comparison.past_roll

