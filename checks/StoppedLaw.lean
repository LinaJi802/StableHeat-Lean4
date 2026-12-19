import checks.ClockedTest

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

/-- The bounded comparison process can differ at the last jump.
The modified drift minus the intensity times the modified jump must
agree before and at the stop. Neither summand is separately integrated. -/
structure Comparison (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (τ : Ω → ℝ) (X X₀ : Track Ω) (D : Fee Ω)
    (U U₀ : Track Ω) (E I : Fee Ω) : Prop where
  law : Process Q N T ρ U U₀ E I
  current : ∀ᵐ w ∂Q, ∀ r ∈ Ico (0:ℝ) (τ w), U r w = X r w
  prior : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) (τ w), U₀ r w = X₀ r w
  quiet : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) (τ w),
    (∀ p : Mark, p.1 = r → N.N w {p} = 0) → U r w = X r w ∧ X r w = X₀ r w
  offset : ∀ᵐ q ∂roll Q a 0 T, q.2.1 ≤ τ q.1 → E q - impulse ρ I q = D q

structure StoppedLaw (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (τ : Ω → ℝ) (X X₀ : Track Ω) (D J : Fee Ω) : Prop where
  cut : Cutoff ℱ T τ
  past : Earlier ℱ X₀
  mark : MarkReal ℱ J
  jumps : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 (τ w) → N.N w {p} ≠ 0 →
    X p.1 w - X₀ p.1 w = J (w,p)
  model : ∃ U U₀ E I, Comparison Q N T ρ τ X X₀ D U U₀ E I

/-- Combined drift. The offset D contains the linear compensation. -/
def charge (ρ : Ω × Mark → ℝ≥0∞) (D J : Fee Ω) (q : Ω × Mark) :=
  D q + impulse ρ J q

lemma Process.local_law (h : Process Q N T ρ X X₀ D J) (hc : Cutoff ℱ T τ)
    (ho : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T,
      (∀ p : Mark, p.1 = r → N.N w {p} = 0) → X r w = X₀ r w)
    (he : ∀ᵐ q ∂roll Q a 0 T, q.2.1 ≤ τ q.1 → D q - impulse ρ J q = E q) :
    StoppedLaw Q N T ρ τ X X₀ E J := by
  refine ⟨hc,h.trace.past,h.points.mark,?_,X,X₀,D,J,h,ae_of_all _ fun _ _ _ => rfl,
    ae_of_all _ fun _ _ _ => rfl,?_,he⟩
  · filter_upwards [h.points.jumps] with w hw p hp hn
    exact hw p (Ioc_subset_Ioc_right (hc.range w).2 hp) hn
  filter_upwards [ho] with w hw r hr hn
  exact ⟨rfl,hw r (Ioc_subset_Ioc_right (hc.range w).2 hr) hn⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Comparison.offset
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.model
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.local_law

