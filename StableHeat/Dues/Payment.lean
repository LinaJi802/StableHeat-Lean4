import StableHeat.Dues.Recent

/-! The two deterministic discounts used on the two sides of the switch. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


variable {Q : Model a} {S : ℝ}

lemma indicator_budget (h : Budget (volume.restrict (Ioc l t)) f C) (hs : s ≤ l) :
    Budget (volume.restrict (Ioc s t)) ((Ioc l t).indicator f) C := by
  have he : (volume.restrict (Ioc s t)).restrict (Ioc l t) =
      volume.restrict (Ioc l t) := Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hs)
  refine ⟨?_,(integrable_indicator_iff measurableSet_Ioc).mpr ?_,?_⟩
  · have hn := h.nn
    rw [← he,EventuallyLE,ae_restrict_iff' measurableSet_Ioc] at hn
    filter_upwards [hn] with r hr
    by_cases hi : r ∈ Ioc l t
    · rw [indicator_of_mem hi]; exact hr hi
    · rw [indicator_of_notMem hi]; exact le_rfl
  · rw [IntegrableOn,he]; exact h.int
  · rw [integral_indicator measurableSet_Ioc,he]; exact h.le

def lastRate (a n T t r : ℝ) :=
  (7/8)*(distant a n T r + (Ioc (cutTime n T t) t).indicator (recent a n T t) r)

lemma distant_meas (a n T) : Measurable (distant a n T) := by unfold distant; fun_prop
lemma recent_meas (a n T t) : Measurable (recent a n T t) := by unfold recent reciprocal; fun_prop

lemma discount_lower (h : Budget (volume.restrict (Ioc s t)) f C) :
    exp (-C) ≤ discount t f s := exp_le_exp.mpr (neg_le_neg h.le)

lemma distant_pos (a n) (ht : t < T) : 0 < distant a n T t :=
  mul_pos (early_pos _ _) (one_div_pos.mpr (sub_pos.mpr ht))

lemma recent_pos (ha : a ∈ Ioo (1:ℝ) 2) (n) (ht : t < T) (hr : r ≤ t) :
    0 < recent a n T t r := one_div_pos.mpr
  (constantV_arg ha.1 (startCap_pos a n (sub_pos.mpr ht)) (sub_nonneg.mpr hr))

def Timely (a n : ℝ) := earlyRate a n*(2*n) ≤ 1

lemma Pilot.before (U : Pilot a C n) (hq : Reach Q R n) (hh : 0 < h)
    (ht : late h n ≤ T-t) (h₀ : T-S ≤ h) (hs : S ≤ s) (hc : s ≤ cutTime n T t)
    (hn : Timely a n) (x) :
    Payment a 1 S s (cone a T x) (backTest a n T x t) (distant a n T) ∧
    exp (-1) ≤ discount s (distant a n T) S := by
  have hp := sub_pos.mp ((late_pos hh n).trans_le ht)
  have he := hc.trans (cut_le U.pos hp)
  have hb := (far_budget U.pos hh hs h₀ (ht.trans (sub_le_sub_left he _))).bigger hn
  refine ⟨⟨distant_meas _ _ _,fun _ hr => (distant_pos _ _ (hr.2.trans_lt (he.trans_lt hp))).le,
    hb.int,?_⟩,discount_lower hb⟩
  intro r hr
  refine ⟨_,U.early hq hp (by unfold cutTime at hc; linarith [hr.2] :
      (T-t)*exp (tick n) ≤ T-r) x,?_⟩
  rw [distant,one_mul,← mul_div_assoc,mul_one]

lemma Pilot.after (U : Pilot a C n) (hq : Reach Q R n) (hh : 0 < h)
    (ht : late h n ≤ T-t) (h₀ : T-s ≤ h) (hc : s ≤ cutTime n T t)
    (hn : Timely a n) (x) :
    Payment a (7/8) s t (cone a T x) (backTest a n T x t) (lastRate a n T t) ∧
    exp (-(1+878*tick n)) ≤ discount t (lastRate a n T t) s := by
  have hp := sub_pos.mp ((late_pos hh n).trans_le ht)
  have he := hc.trans (cut_le U.pos hp)
  have hb := (far_budget U.pos hh he h₀ ht).bigger hn
  have hi := ((hb.add (indicator_budget (U.recent_bound hp) hc)).scale
    (by norm_num : (0:ℝ) ≤ 7/8)).bigger
      (by linarith [U.tickPositive] : (7/8:ℝ)*(1+1003*tick n) ≤ 1+878*tick n)
  refine ⟨⟨measurable_const.mul ((distant_meas _ _ _).add
    ((recent_meas _ _ _ _).indicator measurableSet_Ioc)),?_,hi.int,?_⟩,discount_lower hi⟩
  · intro r hr
    exact mul_nonneg (by norm_num) (add_nonneg (distant_pos _ _ (hr.2.trans_lt hp)).le
      (by rw [indicator_apply]; split
          · exact (recent_pos U.ha n hp hr.2).le
          · exact le_rfl))
  intro r hr
  rcases le_or_gt r (cutTime n T t) with hu|hu
  · refine ⟨_,U.early hq hp (by unfold cutTime at hu; linarith :
      (T-t)*exp (tick n) ≤ T-r) x,?_⟩
    rw [lastRate,indicator_of_notMem (show r ∉ Ioc (cutTime n T t) t from fun h => hu.not_gt h.1),
      add_zero,distant,← mul_div_assoc (earlyRate a n),mul_one]
  · refine ⟨_,U.recent hp hr.2 x,?_⟩
    rw [lastRate,indicator_of_mem (show r ∈ Ioc (cutTime n T t) t from ⟨hu,hr.2⟩)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (distant_pos _ _ (hr.2.trans_lt hp)).le) (by norm_num)

end StableHeat.Growth
