import StableHeat.Tail.Action

/-! An exponential estimate for the mass difference and a uniform tail estimate in the tilted law. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base toll
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

open Poisson SPDE.Dynkin Function
variable {B D z₀ : ℝ}


lemma wage_known (a d μ ν t c) : Known (flow a) (wage a d μ ν t c) := by
  let _ := predict (flow a)
  have hm (η) : Measurable (uncurry (income a d η t c)) :=
    reward_known _ _ _ _ _ measurable_const
  exact continuous_abs.measurable.comp ((hm μ).sub (hm ν))

namespace Couple
variable (H : Couple a d μ ν m)
include H
lemma laplace (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Budget (base a) (fun ω => κ (c*|excess a d μ ν t ω|)) (κ (c*m)+t*(c^a*m)) := by
  have hi : Aware a (wage a d μ ν t c) :=
    ((income_aware H.ha H.hd μ ht c).sub (income_aware H.ha H.hd ν ht c)).absolute
  have he := exp_aware hi (wage_known ..) le_rfl ht (fun ω p hp => by
    simp only [wage,income,reward,ite_eq_right hp,sub_self,abs_zero]) (fun _ _ => abs_nonneg _)
  have hu := H.wage_bound ht hc
  have hv : Budget (base a) (fun ω => Poisson.action (intensity a) (wage a d μ ν t c ω))
      (t*(c^a*m)) := ⟨ae_of_all _ fun _ => action_nn _ _,hu.int.integral_prod_left,
        (integral_prod _ hu.int).symm.trans_le hu.le⟩
  refine exp_control (measurable_const.mul (continuous_abs.measurable.comp (mexcess ..)))
    (fun _ => mul_nonneg hc (abs_nonneg _)) ((H.int ht).abs.const_mul _) ?_ he hv ?_
  · rw [integral_const_mul,integral_congr_ae (show (fun ω => |excess a d μ ν t ω|) =ᵐ[base a]
      excess a d μ ν t from (H.nn _).mono fun ω hw => abs_of_nonneg hw),H.mean ht]
  filter_upwards [H.wage_increment ht hc,H.nn t] with ω hw hn
  rw [abs_of_nonneg hn,hw,← exp_add]
  congr 1; ring

lemma upper_tail (ht : t ∈ Icc (0:ℝ) 1) (hc : 0 < c) :
    Likely (biased a d μ ν m) (2*(c*m + c^(a-1))) (fun ω => excess a d μ ν t ω ≤ 2/c) := by
  let A := {ω | ¬ excess a d μ ν t ω ≤ 2/c}
  have hA : MeasurableSet[flow a t] A :=
    (measurableSet_le (excess_meas ..) measurable_const).compl
  have hB := (flow a).le _ _ hA
  have hh := (H.laplace ht.1 hc.le).scale (show 0 ≤ 2/c by positivity)
  rw [Likely,H.event ht hA,div_le_iff₀ H.pos,← integral_indicator hB]
  refine le_trans (integral_mono_of_nonneg ?_ hh.int ?_) (hh.le.trans ?_)
  · filter_upwards [H.nn t] with ω hn
    by_cases h : ω ∈ A <;> simp only [Set.indicator_apply,A] at * <;> split <;> first | exact hn | exact le_rfl
  · filter_upwards [H.nn t] with ω hn
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h,abs_of_nonneg hn,div_mul_eq_mul_div,le_div_iff₀ hc,κ]
      have hi := (div_lt_iff₀ hc).mp (not_le.mp (show ¬ excess a d μ ν t ω ≤ 2/c from h))
      linarith only [hi,exp_pos (-(c*excess a d μ ν t ω))]
    rw [Set.indicator_of_notMem h]
    exact mul_nonneg (by positivity) (κ_nn _)
  have hm := H.pos
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    ((Jet.κ_cost (mul_pos hc hm).le).trans (Jet.cost_sq (mul_pos hc hm).le))
    (mul_le_of_le_one_left (show 0 ≤ c^a*m by positivity) ht.2))
    (show 0 ≤ 2/c by positivity)) (le_of_eq ?_)
  rw [rpow_sub_one hc.ne']
  field_simp

end Couple

lemma tilted_tail (ha : 1 < a) (B : ℝ) :
    ∃ K > 0, ∀ {d : ℝ} {μ ν : State} {m t : ℝ}, Couple a d μ ν m → m ≤ B →
      t ∈ Icc (0:ℝ) 1 → Likely (biased a d μ ν m) (1/10) (fun ω => excess a d μ ν t ω ≤ K) := by
  have hl : Tendsto (fun c : ℝ => 2*(c*B+c^(a-1))) (𝓝[>] 0) (𝓝 0) := by
    have hp := sub_pos.mpr ha
    have hm : Continuous (fun c : ℝ => 2*(c*B+c^(a-1))) := by fun_prop
    simpa [zero_rpow hp.ne'] using (hm.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨c,hc,hh⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)))).exists
  have hc' : 0 < c := hc
  refine ⟨2/c,by positivity,fun H hb ht => (H.upper_tail ht hc').weaken ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb hc'.le) le_rfl)
    two_pos.le).trans (show 2*(c*B+c^(a-1)) < 1/10 from hh).le

end StableHeat.Cut

