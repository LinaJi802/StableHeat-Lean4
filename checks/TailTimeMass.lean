import checks.PastEvent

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

def terminal (h : ℝ) (u : Timeline 1) := max (window u h 1) 0

lemma terminal_cont (h) : Continuous (terminal h) :=
  (window_cont h 1).max continuous_const

lemma terminal_nn (h u) : 0 ≤ terminal h u := le_max_right .. 

section
variable [IsProbabilityMeasure P] (q : Backed P ℱ Q D m)
  (hd : Measurable (fun p : ℝ × Ω => D p.1 p.2))
  (he : ∀ᵐ w ∂P, ⇑(Z w) =ᵐ[spanTime 1] fun t => D t w)
include q hd

lemma full_int :
    Integrable (fun p : ℝ × Ω => D p.1 p.2) ((spanTime 1).prod P) := by
  rw [integrable_prod_iff hd.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact q.int t ⟨ht.1.le,ht.2⟩
  · refine (integrable_const m).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    refine (q.mean t ht').symm.trans (integral_congr_ae ?_)
    filter_upwards [q.nn t ht'] with w hw
    exact ((Real.norm_eq_abs _).trans (abs_of_nonneg hw)).symm

lemma nonnegative :
    ∀ᵐ w ∂P, 0 ≤ᵐ[spanTime 1] fun t => D t w := by
  refine (Measure.ae_ae_comm (p := fun t w => 0 ≤ D t w)
    (measurableSet_le measurable_const hd)).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact q.nn t ⟨ht.1.le,ht.2⟩

include he

lemma terminal_eq (hh : 0 ≤ h) :
    (fun w => terminal h (Z w)) =ᵐ[P] fun w => ∫ v in Ioc h 1, D v w := by
  filter_upwards [he,nonnegative q hd] with w hw hn
  rw [terminal,window_eq hw hh le_rfl]
  exact max_eq_left (integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hh le_rfl) hn))

end

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.terminal_cont
#print axioms StableHeat.Cut.WindowLimit.full_int
#print axioms StableHeat.Cut.WindowLimit.nonnegative
#print axioms StableHeat.Cut.WindowLimit.terminal_eq

