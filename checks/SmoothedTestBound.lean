import checks.TestLossBound

noncomputable section
namespace StableHeat.Cut.Laplace
open Set Filter Topology Real MeasureTheory ProbabilityTheory SPDE Cloud Heat Levy
open scoped ENNReal NNReal

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C η D : ℝ}
local notation "ρ₀" => ρ a (Lambda a)

def testField (a D b t x : ℝ) := functionV a (fun y => D * heatTest b x y) t

lemma test_le_heat (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 ≤ D) (hb : 0 < b)
    (ht : 0 ≤ t) (x y) :
    testField a D b t x y ≤ D * K (t+b) (y-x) :=
  (((heatTest_data hb x).scale hD).le ha t y).trans_eq (heatTest_prop hD hb ht y x)

lemma test_sup (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 ≤ D) (hb : 0 < b)
    (ht : 0 < t) (x) :
    supremum (testField a D b t x) ≤ D * Form.Z * t^(-(1/2):ℝ) := by
  apply ciSup_le
  intro y
  refine (heatTest_est ha hD hb ht y x).trans_eq ?_
  rw [rpow_neg ht.le,← sqrt_eq_rpow]
  ring

theorem test_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hD : 0 ≤ D)
    (hb : 0 < b) (ht : 0 < t) (x) (X : State) :
    let W := testField a D b t x
    exp (-eval X W) * eval X (fun y => (W y)^a - ψ a d (W y)) ≤
        cutoffFactor a * d^(2-a) * supremum W ∧
    cutoffFactor a * d^(2-a) * supremum W ≤
        (cutoffFactor a * D * Form.Z) * d^(2-a) * t^(-(1/2):ℝ) := by
  have h := ((heatTest_data hb x).scale hD).sol ha t
  refine ⟨(drift_norm ha hd X h.toBB h.nn).2,?_⟩
  refine (mul_le_mul_of_nonneg_left (test_sup ha hD hb ht x)
    ((coefficient a d) ▸ (mixed_pos ha hd).le)).trans_eq ?_
  ring

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.test_le_heat
#print axioms StableHeat.Cut.Laplace.test_sup
#print axioms StableHeat.Cut.Laplace.test_drift

