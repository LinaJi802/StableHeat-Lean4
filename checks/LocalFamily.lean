import checks.ProcessLimit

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

/-- Local zero-drift laws for a bounded likelihood. The auxiliary cutoffs
eventually reach σ on each path outside one null set. -/
structure Family (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (s : ℝ) (σ : Ω → ℝ) (E : Fee Ω) (ζ : ℕ → Ω → ℝ) (V V₀ : ℕ → Track Ω)
    (L : Track Ω) (B : ℝ) : Prop where
  cut : Cutoff ℱ T σ
  mark : MarkReal ℱ E
  seq : ∀ n, Cutoff ℱ T (ζ n)
  sub : ∀ n w, ζ n w ≤ σ w
  reach : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, ζ n w = σ w
  matchPath : ∀ n, ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, V n r w = L (min r (ζ n w)) w
  limit : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, L (min r (σ w)) w = L r w
  cap : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, |L r w| ≤ B
  localLaw : ∀ n, Process Q N T ρ (V n) (V₀ n) 0 (multiplicative (V₀ n) (effLog s (ζ n) E))


variable (D₀ : Family Q N T ρ s σ E ζ V V₀ L B)
include D₀

lemma Family.approach : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) L w := by
  filter_upwards [D₀.reach,ae_all_iff.mpr D₀.matchPath,D₀.limit] with w hw hp he
  filter_upwards [hw] with n hn r hr
  rw [hp _ _ hr,hn,he _ hr]

lemma Family.match_along : ∀ᵐ w ∂Q, agrees T (along V) L w := along_eq D₀.approach

lemma Family.trace : Trace Q ℱ T (along V) (along V₀) :=
  along_trace D₀.approach (fun n => (D₀.localLaw n).trace) D₀.cap

lemma Family.local_bound : uniformOn Q T B V := by
  intro n
  filter_upwards [D₀.matchPath n,D₀.cap] with w hh hw r hr
  rw [hh _ hr]
  exact hw _ ⟨le_min hr.1 ((D₀.seq n).range w).1,(min_le_left _ _).trans hr.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Family.approach
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.match_along
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.trace
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.local_bound

