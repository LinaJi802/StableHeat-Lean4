import checks.DriftAtDensity
import checks.StationaryFee

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open SPDE.Dynkin
variable {b d x : ℝ}

lemma fixed_valid (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) :
    WithDrift (still P a s t (heatTest h x) X Y u v) := by
  have hf := Manuscript.Details.heat_smooth_test hh x
  have hn : ∀ y, 0 ≤ heatTest h x y := fun y => (Jump.heat_pos hh x y).le
  have hi (r) (hr : 0 ≤ r) :
      Integrable (fun ω => total (Ito.endpoint (focus false (heatTest h x))
        (focus true (heatTest h x)) X Y r ω)) P := by
    simp only [fixed_ends,total,probe,Bool.false_eq_true,ite_false,ite_true]
    exact (heat_budget hx hh hr x).int.add (heat_budget hy hh hr x).int
  exact ⟨Ito.valid hx hy ha (focus_family hf hn false) (focus_family hf hn true) hs t,
    fixed_no_drift hx hy hs hh t x,hi s hs, hi t (hs.trans ht),
    fun _ hF => fixed_calculus hx hy ha hs ht hf hn hF⟩

/-- Itô's identity in expectation, using the fixed heat test throughout.
The ordinary drift is retained. The zero offset follows by dominated
convergence in each of the four terms. -/
theorem fixed_drift_law (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    (still P a s t (heatTest h x) X Y u v).Law (shifted q ε) := by
  have hv := fixed_valid hx hy ha hs ht hh x
  rcases he.eq_or_lt with rfl|he'
  · refine remove_drift q hv ?_ (fixed_no_jump hx hy (zero_lt_one.trans ha.1) hs hh t x)
    simp only [still,Ito.sample,major,fixed_obs_total,fixed_jump_total]
    exact fixedFees_int q hx hy ha hs hh t x
  exact shifted_law_drift q hv he'

end StableHeat.Physical

#print axioms StableHeat.Physical.fixed_valid
#print axioms StableHeat.Physical.fixed_drift_law

