import StableHeat.Wake.Bell

/-! The translated backward tests and the early and terminal hazard estimates. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


variable {M₁ : Model a}

lemma terminal_shift (a n h x) :
    terminal a n h x = fun y => terminal a n h 0 (-x+y) := by
  funext y
  simp only [terminal,observation,cloud,infiniteTest,neg_zero,zero_add,sub_eq_neg_add]

lemma back_shift (ha : a ∈ Ioo (1:ℝ) 2) (n x y s) (ht : t < T) :
    backTest a n T x t s y = expansion a n (T-t) (T-s) (y-x) := by
  rw [backTest,terminal_shift a n (T-t) x,(terminal_data ha n (sub_pos.mpr ht) 0).translate ha,
    expansion,delay,show T-s-(T-t) = t-s by ring,sub_eq_neg_add y]

lemma Pilot.return_est (U : Pilot a C n) (hr : Reach M₁ R n) (ht : t < T)
    (hs : (T-t)*exp (tick n) ≤ T-s) (x y) :
    backTest a n T x t s y - cone a T x s y ≤
      decay a n*(T-s)^(-p a)*exp (-(1/3)*((y-x)/√(T-s))^2) := by
  rw [back_shift U.ha n x y s ht]
  simpa only [departure,infiniteTest,sub_zero,cone] using
    U.depart hr (sub_pos.mpr ht) hs (y-x)

lemma decay_le (ha : a ∈ Ioo (1:ℝ) 2) (hn : 0 < n) : decay a n ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (rho_pos ha).le (by norm_num))) (tick_pos hn).le)

def earlyRate (a n : ℝ) := decay a n ^ (a-1)
lemma early_pos (a n) : 0 < earlyRate a n := rpow_pos_of_pos (decay_pos _ _) _

lemma Pilot.early (U : Pilot a C n) (hr : Reach M₁ R n) (ht : t < T)
    (hs : (T-t)*exp (tick n) ≤ T-s) (x y) :
    backTest a n T x t s y^(a-1) - cone a T x s y^(a-1) ≤ earlyRate a n/(T-s) := by
  have hst : s ≤ t := by
    linarith only [hs,le_mul_of_one_le_right (sub_nonneg.mpr ht.le)
      (one_le_exp_iff.mpr U.tickPositive.le)]
  have hp := sub_pos.mpr (hst.trans_lt ht)
  have he := back_order U.ha n x ht hst y
  have hh := (U.return_est hr ht hs x y).trans (mul_le_of_le_one_right
    (mul_nonneg (decay_pos _ _).le (rpow_nonneg hp.le _))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))
  refine (diff_power U.ha ((infinite_data U.ha hp x).nn y) he).trans
    ((rpow_le_rpow (sub_nonneg.mpr he) hh (sub_nonneg.mpr U.ha.1.le)).trans_eq ?_)
  rw [mul_comm,factor_power U.ha.1 hp (decay_pos _ _).le,earlyRate]

def startCap (a n h : ℝ) := 2*demand a n h

lemma startCap_pos (a n) (hh : 0 < h) : 0 < startCap a n h :=
  mul_pos (by norm_num) (demand_pos _ _ hh)

lemma Pilot.end_cap (U : Pilot a C n) (hh : 0 < h) (x y) :
    terminal a n h x y ≤ startCap a n h := by
  rw [terminal_shift]
  exact (U.initial hh _).trans (mul_le_of_le_one_right (startCap_pos a n hh).le
    (halo_le (mul_pos width_pos hh) _))

lemma Pilot.recent (U : Pilot a C n) (ht : t < T) (hs : s ≤ t) (x y) :
    backTest a n T x t s y^(a-1) - cone a T x s y^(a-1) ≤
      1/((startCap a n (T-t))^(1-a)+(a-1)*(t-s)) := by
  have hd := sub_pos.mpr ht
  have hv := sub_nonneg.mpr hs
  have hf := terminal_data U.ha n hd x
  have hc := startCap_pos a n hd
  have he : backTest a n T x t s y ≤ constantV a (startCap a n (T-t)) (t-s) := by
    rw [backTest]
    rcases hv.eq_or_lt with h|h
    · rw [← h,functionV_zero,constantV_zero U.ha.1 hc]
      exact U.end_cap hd _ _
    exact hf.constant_bound U.ha hc (U.end_cap hd x) h y
  have hu := (infinite_data U.ha (sub_pos.mpr (hs.trans_lt ht)) x).nn y
  refine (sub_le_self _ (rpow_nonneg hu _)).trans
    ((rpow_le_rpow ((hf.sol U.ha (t-s)).nn y) he (sub_nonneg.mpr U.ha.1.le)).trans_eq ?_)
  rw [constantV,← rpow_mul (constantV_arg U.ha.1 hc hv).le,neg_mul,p_mul U.ha.1,
    rpow_neg_one,one_div]

end StableHeat.Growth
