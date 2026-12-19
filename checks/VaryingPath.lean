import checks.MassStabilityInTime

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

theorem mass_path_stability (ha : a ∈ Ioo (1:ℝ) 2) (hd : ∀ n, 0 < D₀ n)
    (hm : Tendsto μ₀ atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ w, dist (cutTotal a (D₀ n) (μ₀ n) w)
      (cutTotal a (D₀ n) μ w) ∂base a) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := ((mass_cont.tendsto _).comp hm).bddAbove_range
  simp_rw [dist_expect ha (hd _) _ _]
  conv_rhs => rw [← integral_zero (μ := spanTime 1) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => B + mass μ)
    (fun n => ((on_strip ha (hd n) (μ₀ n)).sub
      (on_strip ha (hd n) μ)).abs.integral_prod_left.aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
    have hi := (mass_moment ha (hd n) (μ₀ n) ht.1.le).int
    have hj := (mass_moment ha (hd n) μ ht.1.le).int
    refine (integral_mono (hi.sub hj).abs (hi.add hj) fun w => ?_).trans ?_
    · simpa only [Pi.add_apply,Pi.sub_apply,abs_of_nonneg (mass_nn _)] using
        abs_sub (mass (state a (D₀ n) (μ₀ n) t w)) (mass (state a (D₀ n) μ t w))
    · rw [integral_add' hi hj,mass_mean ha (hd n) _ ht.1.le,mass_mean ha (hd n) _ ht.1.le]
      exact add_le_add_left (hB (mem_range_self n)) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mass_stability ha hd hm ht.1.le

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.mass_path_stability

