import checks.PairLimit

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

variable {U V : Ω → ℝ} {Lₙ : ℕ → Ω → ℝ} {Jₙ : ℕ → Fee Ω} {Λ : Measure (Ω × Mark)}

/-- A terminal variable with the correct squared distances to bounded martingales. -/
structure NormTest (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (U : Ω → ℝ) (I : Fee Ω) : Prop where
  energy : Integrable (bracket ρ I) (roll Q a 0 T)
  test : ∀ {X X₀ J}, Process Q N T ρ X X₀ 0 J →
    PairNorm Q (roll Q a 0 T) ρ U I (fun w => move X w 0 T) J

/-- The L² extension of a terminal compensated integral, specified by
isometries against all tests. This formulation allows iterated localization. -/
structure TerminalIntegral (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (U : Ω → ℝ) (I : Fee Ω) : Prop where
  energy : Integrable (bracket ρ I) (roll Q a 0 T)
  dist : ∀ {V J}, NormTest Q N T ρ V J → PairNorm Q (roll Q a 0 T) ρ U I V J

lemma Process.free_test [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Process Q N T ρ X X₀ 0 I) (C₀ : Balance N Q T ρ) :
    NormTest Q N T ρ (fun w => move X w 0 T) I :=
  ⟨h.energy,fun g => h.free_pair g C₀⟩

lemma Process.free (h : Process Q N T ρ X X₀ 0 I) :
    TerminalIntegral Q N T ρ (fun w => move X w 0 T) I :=
  ⟨h.energy,fun t => (t.test h).symm⟩

namespace TerminalIntegral

lemma same (h : TerminalIntegral Q N T ρ U I) (e : U =ᵐ[Q] V) :
    TerminalIntegral Q N T ρ V I := ⟨h.energy,fun t => (h.dist t).congr e⟩

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]

lemma test (h : TerminalIntegral Q N T ρ U I) (C₀ : Balance N Q T ρ) :
    NormTest Q N T ρ U I := ⟨h.energy,fun g => h.dist (g.free_test C₀)⟩

theorem limit (C₀ : Balance N Q T ρ) (h : JumpLimit (roll Q a 0 T) ρ Jₙ J)
    (hw : ∀ᵐ w ∂Q, Tendsto (fun n => Lₙ n w) atTop (𝓝 (W w)))
    (hs : ∀ n, TerminalIntegral Q N T ρ (Lₙ n) (Jₙ n)) :
    TerminalIntegral Q N T ρ W J :=
  ⟨h.energy,fun t => PairNorm.limit h hw t.energy (fun n => (hs n).energy)
    (fun n => (hs n).dist t) (fun n k => (hs n).dist ((hs k).test C₀))⟩

theorem isometry (h : TerminalIntegral Q N T ρ U I) (C₀ : Balance N Q T ρ) :
    IsometryAt Q U (debit a T (bracket ρ I)) := by
  have hx := h.dist ((constant Q N T ρ 0).free_test C₀)
  have he := debit_integral h.energy
  refine ⟨?_,he.1,?_⟩
  · simpa [move,flat] using hx.int
  rw [he.2]
  simpa [move,flat] using hx.norm

end TerminalIntegral

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.free
#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.same
#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.limit
#print axioms StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.isometry

