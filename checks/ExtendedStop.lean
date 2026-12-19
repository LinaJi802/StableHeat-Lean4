import checks.SmoothExtension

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

variable {f f' F₁ F₂ : ℝ → ℝ} {δ ε : ℝ}

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
  (C₀ : Balance N Q T ρ) (hx : StoppedLaw Q N T ρ τ X X₀ D J)
  (he : Extension δ f f' F₁ F₂) (hl : FloorBefore Q τ X δ)

include C₀ he hl in
lemma Comparison.extension (g : Comparison Q N T ρ τ X X₀ D U U₀ E I)
    (hc : Cutoff ℱ T τ) :
    ∃ V V₀ M K, Comparison Q N T ρ τ (act f X) (act f X₀) (ruleOffset f' X₀ D) V V₀ M K := by
  have hh := held_eq hc g.law.trace
  have hz := g.floor hc hl
  have hb : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      δ ≤ held T τ U l w ∨ held T τ U r w = held T τ U l w := by
    filter_upwards [g.current,hh,hl] with w hu hv hd l r hv₁ hv₂ _
    by_cases ht : l < τ w
    · left
      rw [hv,min_eq_left ht.le,hu _ ⟨hv₁,ht⟩]
      exact hd _ ⟨hv₁,ht⟩
    right
    rw [hv,hv,min_eq_right (not_lt.mp ht),min_eq_right ((not_lt.mp ht).trans hv₂)]
  refine ⟨_,_,_,_,(g.law.stopped hc).extension C₀ he hb,?_,?_,?_,?_⟩
  · filter_upwards [g.current,hh,hl] with w hu hv hd r hr
    rw [act,act,hv,min_eq_left hr.2.le,hu _ hr,(he.same _ (hd _ hr)).1]
  · filter_upwards [g.prior,hz] with w hu hd r hr
    rw [act,act,heldAt,ite_eq_right (not_lt.mpr hr.2),hu _ hr,(he.same _ (hd _ hr)).1]
  · filter_upwards [g.quiet,hh,hz] with w hu hv hd r hr ho
    obtain ⟨h₁,h₂⟩ := hu _ hr ho
    simp only [act,hv,min_eq_left hr.2,h₁,h₂,(he.same _ (hd _ hr)).1,and_self]
  filter_upwards [roll_time Q a 0 T,g.offset,g.past_roll,
    Measure.quasiMeasurePreserving_fst.ae hz] with q ht hd hp hh' hq
  let z := q.2.1
  have hg : heldAt T τ U U₀ z q.1 = pastValue X₀ q := by
    rw [heldAt,ite_eq_right (not_lt.mpr hq)]
    exact hp hq
  have hk := (he.same _ (hh' z ⟨ht.1,hq⟩)).2
  have hj : pastValue (act F₂ (heldAt T τ U U₀)) q = f' (pastValue X₀ q) :=
    (congrArg F₂ hg).trans hk
  rw [oneFee,ruleOffset,hj,← hd hq]
  simp only [impulse,paidUntil,ite_eq_left hq]
  ring

include C₀ hx he hl in
theorem StoppedLaw.extension :
    StoppedLaw Q N T ρ τ (act f X) (act f X₀) (ruleOffset f' X₀ D) (diffStep f X₀ J) := by
  obtain ⟨U,U₀,E,I,g⟩ := hx.model
  refine ⟨hx.cut,he.meas.comp hx.past,((hx.past.mark.add hx.mark).unary he.meas).sub
    (hx.past.mark.unary he.meas),?_,g.extension C₀ he hl hx.cut⟩
  filter_upwards [hx.jumps] with w hw p hp hn
  simp [act,diffStep,pastValue,← hw p hp hn]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Comparison.extension
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.extension

