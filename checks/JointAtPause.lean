import checks.ConditionalSurvivingProduct

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def shortValue (H : Target) (a d x y : ℝ) (i : ℕ) (u v : States) :=
  survivalValue a d u v (lens (grid i) x) (lens (grid i) y) (H.pause i)

lemma short_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (H : Target) (h : grid i ≤ |x-y|) :
    Budget (base a) (shortValue H a d x y i u v) (exp 1 * (net u * net v)) :=
  (surviving_product ha hd hu hv (H.hl _ (grid_pos i) x) (H.hl _ (grid_pos i) y)
    (disjoint_lens (grid_pos _) h) (H.duration i).1.le).bigger
      (mul_le_mul_of_nonneg_right (product_rate H i) (mul_nonneg hu.nn hv.nn))

theorem short_conditional (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (H : Target) (h : grid i ≤ |x-y|) :
    ∀ᵐ w ∂base a, (base a)[shortValue H a d x y i u v | flow a 0] w ≤
      exp 1 * (net u * net v) := by
  filter_upwards [conditional_product ha hd hu hv (H.hl _ (grid_pos i) x) (H.hl _ (grid_pos i) y)
    (disjoint_lens (grid_pos _) h) (H.duration i).1.le] with w hw
  exact hw.trans (mul_le_mul_of_nonneg_right (product_rate H i) (mul_nonneg hu.nn hv.nn))

/-- The three necessary conditions that are visible at the short
horizon, including strict survival past its right endpoint. -/
def atPause (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (T z : ℝ) :=
  running (pairExit a d u v f g) T ∩ {w |
    3*z/4 ≤ localTest f (evolve a d u T w) ∧
    net (evolve a d v T w) ≤ 2*localTest g (evolve a d v T w)}

lemma pause_read (a d u v) (hf : Mask f L) (hg : Mask g L) (T z) :
    MeasurableSet[flow a T] (atPause a d u v f g T z) :=
  (running_read (pair_stops a d u v hf hg) T).inter
    ((measurableSet_le measurable_const (read_tested a d u.1 u.2 hf.reg.bb T)).inter
      (measurableSet_le (excess_meas a d v.1 v.2 T)
        (measurable_const.mul (read_tested a d v.1 v.2 hg.reg.bb T))))

lemma pause_value (hz : 0 ≤ z) (hv : Ordered (evolve a d v T w))
    (he : w ∈ atPause a d u v f g T z) :
    3*z * net (evolve a d v T w) ≤ 8 * survivalValue a d u v f g T w := by
  obtain ⟨h₁,h₂,h₃⟩ := he
  rw [survivalValue,indicator_of_mem h₁]
  have hi := mul_le_mul h₂ h₃ hv.nn (by linarith only [hz,h₂])
  change _ ≤ 8 * (localTest f (evolve a d u T w) * localTest g (evolve a d v T w))
  linarith only [hi]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.short_budget
#print axioms StableHeat.Cut.Concentration.short_conditional
#print axioms StableHeat.Cut.Concentration.pause_read
#print axioms StableHeat.Cut.Concentration.pause_value

