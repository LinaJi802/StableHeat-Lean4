import checks.SecantContinuity

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)

def resetTime (s : ℝ) (u : SpaceTime) (t : ℝ) := u (max t 0+s)

lemma resetTime_zero (s) (u : SpaceTime) : resetTime s u 0 = u s := by simp [resetTime]

lemma resetTime_cont (hs : 0 < s) (h : ∀ t > 0, ∀ x,
    ContinuousAt (Function.uncurry u) (t,x)) :
    Continuous (Function.uncurry (resetTime s u)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have he : 0 < max z.1 0+s := add_pos_of_nonneg_of_pos (le_max_right _ _) hs
  exact (h _ he z.2).comp (f := fun w : ℝ × ℝ => (max w.1 0+s,w.2)) (x := z)
    (by fun_prop)

lemma field_of_bounded (h : Continuous (Function.uncurry u))
    (hb : ∃ C ≥ 0, ∀ t x, |u t x| ≤ C) : Field u :=
  ⟨h.measurable,fun _ => h.comp (continuous_const.prodMk continuous_id'),
    fun _ => h.comp (continuous_id'.prodMk continuous_const),hb⟩

lemma source_restart {Q : SpaceTime} {k : ℝ → ℝ} (hq : Free Q) (hc : Control F Q k)
    (hk : Rate k) (hu : Evolves Q F u) (hs : 0 < s) :
    SPDE.Duhamel (resetTime s u) (fun r x => -(resetTime s F r x)) := by
  intro t ht x
  have hh := hu.restart hq hc hk hs (le_add_of_nonneg_left ht : s ≤ t+s) x
  rw [resetTime,max_eq_left ht,resetTime_zero,hh,back,add_sub_cancel_right,sub_eq_add_neg]
  congr 1
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (back F (t+s) x) s
  rw [zero_add,intervalIntegral.integral_of_le ht] at he
  rw [← he,J,← integral_neg]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
  simp only [back,resetTime,max_eq_left hr.1.le,add_sub_add_right_eq_sub,P,integral_neg,neg_neg]

end StableHeat.Mix

#print axioms StableHeat.Mix.resetTime_cont
#print axioms StableHeat.Mix.field_of_bounded
#print axioms StableHeat.Mix.source_restart

