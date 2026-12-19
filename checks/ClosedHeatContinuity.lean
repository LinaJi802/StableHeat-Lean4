import checks.DeficitStrongOne
import checks.PhysicalDerivative

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma reward_on_closed (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (x : ℝ) :
    ContinuousOn (fun r => reward q P X Y s r x) (Icc h 1) ∧
    ∀ r ∈ Icc h (1:ℝ), ‖reward q P X Y s r x‖ ≤ Form.Z/√(h/2)*(2*mass μ) := by
  have hi := (mass_pair hx hy hs).scale
    (div_nonneg Form.Z_pos.le (sqrt_nonneg (h/2)))
  have he (r) (hr : r ∈ Icc h (1:ℝ)) : ∀ᵐ w ∂P, ‖endpoint q X Y s r x w‖ ≤
      Form.Z/√(h/2)*(mass (X s w)+mass (Y s w)) := by
    filter_upwards with w
    rw [Real.norm_eq_abs]
    exact (endpoint_control q X Y s x w hh).bound r
      ⟨(half_lt_self hh).le.trans hr.1,hr.2⟩
  constructor
  · refine continuousOn_of_dominated (F:=fun r => endpoint q X Y s r x)
      (fun _ _ => (mendpoint q hx hy hs measurable_const measurable_const
        measurable_id').aestronglyMeasurable) he hi.int ?_
    filter_upwards with w r hr
    exact (endpoint_control q X Y s x w (hh.trans_le hr.1)).cont.continuousWithinAt
  exact fun r hr => (norm_integral_le_of_norm_le hi.int (he r hr)).trans hi.le

lemma score_on_closed (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : 0 < h) :
    ContinuousOn (score q T P X Y s) (Icc h 1) := by
  refine continuousOn_of_dominated (F:=fun r x => ratio T (s+r) x * reward q P X Y s r x)
    (fun _ hr => (score_budget q T hx hy hs.1 (hh.trans_le hr.1)).int.aestronglyMeasurable)
    ?_ (integrable_const (unitCap T*(Form.Z/√(h/2)*(2*mass μ)))) ?_
  · intro r hr
    filter_upwards with x
    rw [norm_mul]
    have hb := (ratio_control hs hh x).bound r ⟨(half_lt_self hh).le.trans hr.1,hr.2⟩
    exact mul_le_mul (by rwa [Real.norm_eq_abs]) ((reward_on_closed q hx hy hs.1 hh x).2 r hr)
      (norm_nonneg _) (unitCap_pos _).le
  filter_upwards with x
  exact ContinuousOn.mul (fun t _ => (ratio_time T s x t).continuousWithinAt)
    (reward_on_closed q hx hy hs.1 hh x).1

end StableHeat.Physical

#print axioms StableHeat.Physical.reward_on_closed
#print axioms StableHeat.Physical.score_on_closed

