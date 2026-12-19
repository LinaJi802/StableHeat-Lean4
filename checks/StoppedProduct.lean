import checks.MixStopped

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

def prodOffset (X₀ Y₀ : Track Ω) (D E : Fee Ω) (q : Ω × Mark) :=
  pastValue Y₀ q * D q + pastValue X₀ q * E q

include hx hy C₀ in
lemma StoppedLaw.mul :
    StoppedLaw Q N T ρ τ (timesTrack X Y) (timesTrack X₀ Y₀)
      (prodOffset X₀ Y₀ D E) (productMark X₀ Y₀ J K) := by
  obtain ⟨U,U₀,D',I,h⟩ := hx.model
  obtain ⟨V,V₀,E',I',g⟩ := hy.model
  refine ⟨hx.cut,?_,?_,?_,_,_,_,_,h.law.mul g.law C₀,?_,?_,?_,?_⟩
  · exact (show Measurable[pred ℱ] _ from hx.past).mul hy.past
  · exact ((hy.past.mark.mul hx.mark).add (hx.past.mark.mul hy.mark)).add (hx.mark.mul hy.mark)
  · filter_upwards [hx.jumps,hy.jumps] with w hu hv p hp hn
    simp only [productMark,← hu p hp hn,← hv p hp hn,timesTrack,pastValue]
    ring
  · filter_upwards [h.current,g.current] with w hu hv r hr
    rw [timesTrack,timesTrack,hu r hr,hv r hr]
  · filter_upwards [h.prior,g.prior] with w hu hv r hr
    rw [timesTrack,timesTrack,hu r hr,hv r hr]
  · filter_upwards [h.quiet,g.quiet] with w hu hv r hr h₀
    obtain ⟨h₁,h₂⟩ := hu r hr h₀
    obtain ⟨h₃,h₄⟩ := hv r hr h₀
    simp only [timesTrack,h₁,h₂,h₃,h₄,and_self]
  filter_upwards [h.offset,g.offset,h.past_roll,g.past_roll] with q hu hv h₁ h₂ hq
  simp only [prodOffset,← hu hq,← hv hq,impulse,productFee,productMark,h₁ hq,h₂ hq]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.mul

