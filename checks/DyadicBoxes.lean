import StableHeat.Selection.Compact
import StableHeat.Randomized.Box

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

/-- Index zero stands for the first constraint, of size one half. -/
def budget (k : ℕ) : ℝ≥0 := (1/2)^(k+1)

lemma budget_pos (k : ℕ) : 0 < budget k := by unfold budget; positivity

lemma budget_sum (B : ℝ≥0) :
    ∑' k, ((B * budget k : ℝ≥0) : ℝ≥0∞) = B := by
  apply HasSum.tsum_eq
  rw [ENNReal.hasSum_coe,← NNReal.hasSum_coe]
  convert hasSum_geometric_two' B using 1
  ext k
  simp [budget,pow_succ]
  ring

lemma budget_lim : Tendsto budget atTop (𝓝 0) :=
  (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

def tailBox (R : ℕ → ℝ) (k : ℕ) := Icc (-R k) (R k)

def confined (C : ℝ≥0) (R : ℕ → ℝ) : Set State :=
  {ν | ν univ ≤ C ∧ ∀ k, ν (tailBox R k)ᶜ ≤ budget k}

lemma confined_compact (C : ℝ≥0) (R : ℕ → ℝ) : IsCompact (confined C R) :=
  isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C budget_lim
    (fun _ => isCompact_Icc) (.inl inferInstance)

lemma confined_meas (C : ℝ≥0) (R : ℕ → ℝ) : MeasurableSet (confined C R) := by
  refine (Loeb.mevent (E := ℝ) MeasurableSet.univ C).inter
    (s₂ := {ν : State | ∀ k, ν (tailBox R k)ᶜ ≤ budget k}) ?_
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => Loeb.mevent measurableSet_Icc.compl (budget k)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.budget_sum
#print axioms StableHeat.Selection.Randomized.confined_compact
#print axioms StableHeat.Selection.Randomized.confined_meas

