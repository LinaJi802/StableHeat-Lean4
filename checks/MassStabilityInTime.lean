import checks.ProjectedMass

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

lemma on_strip (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    Integrable (fun q : ℝ × World => mass (state a d μ q.1 q.2))
      ((spanTime 1).prod (base a)) := by
  have hm : Measurable (fun q : ℝ × World => mass (state a d μ q.1 q.2)) :=
    mass_meas.comp (mstate _ _ _ measurable_fst measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (mass_moment ha hd μ ht.1.le).int
  · refine (integrable_const (mass μ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (mass_nn _),mass_mean ha hd μ ht.1.le]

lemma dist_ae (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) :
    (fun w => dist (cutTotal a d μ w) (cutTotal a d ν w)) =ᵐ[base a]
      fun w => ∫ t, |mass (state a d μ t w)-mass (state a d ν t w)| ∂spanTime 1 := by
  filter_upwards [cutTotal_ae ha hd μ,cutTotal_ae ha hd ν] with w hu hv
  rw [time_distance,Loeb.delta]
  apply integral_congr_ae
  filter_upwards [hu,hv] with t ht hs
  rw [ht,hs]

lemma dist_integrable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) :
    Integrable (fun w => dist (cutTotal a d μ w) (cutTotal a d ν w)) (base a) :=
  ((on_strip ha hd μ).sub (on_strip ha hd ν)).abs.integral_prod_right.congr
    (dist_ae ha hd μ ν).symm

lemma dist_expect (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) :
    (∫ w, dist (cutTotal a d μ w) (cutTotal a d ν w) ∂base a) =
      ∫ t, ∫ w, |mass (state a d μ t w)-mass (state a d ν t w)| ∂base a ∂spanTime 1 := by
  rw [integral_congr_ae (dist_ae ha hd μ ν)]
  exact (integral_integral_swap ((on_strip ha hd μ).sub (on_strip ha hd ν)).abs).symm

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.on_strip
#print axioms StableHeat.Cut.WindowLimit.dist_ae
#print axioms StableHeat.Cut.WindowLimit.dist_integrable
#print axioms StableHeat.Cut.WindowLimit.dist_expect

