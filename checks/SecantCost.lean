import checks.LocalStrengthCost
import checks.DuhamelLimit

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

theorem slope_joint (ha : a ∈ Ioo (1:ℝ) 2) :
    Continuous (fun z : ℝ × ℝ => Mix.slope a z.1 z.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_const.mul (((continuous_fst.comp continuous_fst).add
    (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub
      (continuous_fst.comp continuous_fst)))).rpow_const
        (fun _ => .inr (sub_nonneg.mpr ha.1.le)))

namespace Input
variable (H : Input a l f)
include H

theorem secant_cost (hd : 0 < d) (hh : l + d ≤ 2 * L) (hc : ∀ z, |f z| ≤ C) :
    Majorized (θrate a l d f) (pointPrice a L C) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (Y a l f p.1 p.2,Y a (l+d) f p.1 p.2)
  have hm : Measurable g := H.mild.meas.prodMk (H.bump hd.le).mild.meas
  refine ⟨?_,?_⟩
  · change Measurable ((fun z : ℝ × ℝ => Mix.slope a z.1 z.2) ∘ g)
    exact (slope_joint H.ha).measurable.comp hm
  intro t ht x
  rw [abs_of_nonneg (H.rate_nn hd.le ht x)]
  exact (slope_bounds H.ha (H.nn ht x) (H.up hd.le ht x)).2.trans
    ((H.bump hd.le).source_budget hh hc ht x)

theorem limit_cost (hl : l ≤ 2 * L) (hc : ∀ z, |f z| ≤ C) :
    Majorized (rateAt a l f) (pointPrice a L C) := by
  refine ⟨measurable_const.mul (H.mild.meas.pow_const (a-1)),fun s hs x => ?_⟩
  have hn : 0 ≤ rateAt a l f s x :=
    mul_nonneg (zero_lt_one.trans H.ha.1).le (rpow_nonneg (H.nn hs x) _)
  rw [abs_of_nonneg hn]
  exact H.source_budget hl hc hs x

lemma secant_from_point (hd : 0 < d) : Within K (diff a l d f) :=
  ⟨measurable_const.mul (((H.bump hd.le).mild.meas).sub H.mild.meas),
    fun _ ht x => (H.diff_bounds hd ht x).1,fun _ ht x => (H.diff_bounds hd ht x).2⟩

theorem secant_evolves (hd : 0 < d) :
    Evolves K (insertPotential (θrate a l d f) (diff a l d f)) (diff a l d f) := by
  intro s hs x
  rw [H.evolves hd s hs x]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg (fun u => P (s-t) u x) (funext (H.change_eq hd ht.1))

end Input

end StableHeat.Mix

#print axioms StableHeat.Mix.slope_joint
#print axioms StableHeat.Mix.Input.secant_cost
#print axioms StableHeat.Mix.Input.limit_cost
#print axioms StableHeat.Mix.Input.secant_from_point
#print axioms StableHeat.Mix.Input.secant_evolves

