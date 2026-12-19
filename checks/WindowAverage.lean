import checks.ExcessInLaw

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

def window (u : Timeline 1) (s t : ℝ) := ∫ v in Ioc s t, u v ∂spanTime 1
def avg (r : ℝ) (u : Timeline 1) (s : ℝ) := window u s (s+r) / r

lemma window_bound (u v : Timeline 1) (s t) :
    |window u s t - window v s t| ≤ dist u v := by
  rw [window,window,time_distance,Loeb.delta,
    ← integral_sub (L1.integrable_coeFn u).integrableOn (L1.integrable_coeFn v).integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs
      (ae_of_all _ fun _ => abs_nonneg _))

lemma window_cont (s t) : Continuous (fun u => window u s t) := by
  suffices LipschitzWith 1 (fun u => window u s t) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr (fun u v => ?_)
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using window_bound u v s t

lemma window_eq (hu : ⇑u =ᵐ[spanTime 1] f) (hs : 0 ≤ s) (ht : t ≤ 1) :
    window u s t = ∫ v in Ioc s t, f v := by
  rw [window,setIntegral_congr_ae measurableSet_Ioc
    (hu.mono fun _ h _ => h),spanTime,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hs ht)]

lemma avg_cont (hr : 0 < r) (u : Timeline 1) : Continuous (avg r u) := by
  have hi := L1.integrable_coeFn u
  have hc := hi.continuous_primitive 0
  refine (((hc.comp (continuous_id'.add (continuous_const (y := r)))).sub hc).div_const r).congr
    (fun s => ?_)
  change ((∫ t in (0:ℝ)..s+r, u t ∂spanTime 1) - ∫ t in (0:ℝ)..s, u t ∂spanTime 1)/r = _
  rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_of_le (show s ≤ s+r by linarith)]
  rfl

lemma avg_bound (hr : 0 < r) (u v : Timeline 1) (s) :
    |avg r u s - avg r v s| ≤ dist u v/r := by
  rw [avg,avg,← sub_div,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right (window_bound ..) hr.le

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.window_bound
#print axioms StableHeat.Cut.WindowLimit.window_cont
#print axioms StableHeat.Cut.WindowLimit.window_eq
#print axioms StableHeat.Cut.WindowLimit.avg_cont
#print axioms StableHeat.Cut.WindowLimit.avg_bound

