import StableHeat.Variation.Births

/-! Variation and continuous motion of tested cutoff paths. The controlling random variable is integrable. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}


def reserve (a d : ℝ) (μ : State) (T L : ℝ) (ω : World) :=
  (1+(L+kill a d)*T)*(mass μ + sumN (income a d μ T 1) ω)
lemma reserve_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ T) (L) :
    Integrable (reserve a d μ T L) (base a) :=
  ((integrable_const _).add (income_aware ha hd μ ht 1).compensation.2.1).const_mul _

lemma Mask.abs_le (hf : Mask f L) (x) : |f x| ≤ 1 := (abs_of_nonneg (hf.nn _)).trans_le (hf.le _)
lemma Mask.drift (hf : Mask f L) (hk : 0 ≤ kill a d) (ν : State) :
    |eval ν (fun x => 1/2*lap f x) - kill a d * eval ν f| ≤ (L+kill a d)*SPDE.mass ν := by
  refine (abs_sub ..).trans ?_
  rw [add_mul,abs_mul,abs_of_nonneg hk]
  have hv : ∀ x, |1/2*lap f x| ≤ L := fun x => by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (hf.curvature _)
  refine add_le_add (bound_eval ν hv) (mul_le_mul_of_nonneg_left ?_ hk)
  simpa using bound_eval ν hf.abs_le

namespace Good
variable (hw : Good a d μ ω)
lemma motion (hf : Mask f L) (ha : 0 < a) (hd : 0 ≤ d) (hk : 0 ≤ kill a d)
    (hs : 0 ≤ s) (ht : s ≤ t) (hT : t ≤ T) :
    |(∫ r in Ioc s t, slope a d (fun _ => f) (fun _ x => 1/2*lap f x)
        (fun r => state a d μ r ω) r)| ≤
      ((L+kill a d)*(mass μ + hw.deposit T))*(t-s) := by
  refine abs_integral_le_integral_abs.trans (le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const ((L+kill a d)*(mass μ + hw.deposit T)))
      ?_) (le_of_eq ?_))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hf.drift hk _).trans (mul_le_mul_of_nonneg_left
      (hw.mass_bound ha hd hk (hs.trans hr.1.le) (hr.2.trans hT)) (add_nonneg hf.pos hk))
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc_of_le ht,mul_comm]

lemma jump_sum_bound (hf : Mask f L) (ht : s ≤ t) :
    |∑ p ∈ hw.points t, reward a d μ s t (fun _ => f) ω p| ≤ hw.deposit t - hw.deposit s := by
  rw [← hw.receipt ht]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro p hp
  simp only [reward]
  split
  · rw [abs_mul,abs_of_nonneg (size_nn ..)]
    exact mul_le_mul_of_nonneg_left (hf.abs_le _) (size_nn ..)
  simp

lemma paced (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hf : Mask f L)
    (hi : Integrable (income a d μ T 1 ω) (N ω)) :
    Paced T (reserve a d μ T L ω) (fun t => eval (state a d μ t ω) f) (hw.moments f T) := by
  have hk := (kill_pos ha hd).le
  let C := (L+kill a d)*(mass μ + hw.deposit T)
  have hn := mass_nn μ
  have hp := hw.deposit_nn T
  refine ⟨C,mul_nonneg (add_nonneg hf.pos hk) (add_nonneg hn hp),
    fun t => C*t+hw.deposit t,?_,?_⟩
  · rw [reserve,← hw.deposit_income hi]
    unfold C
    linarith only [hn,hw.deposit_nn 0]
  intro s t hs ht hT
  have ha' := zero_lt_one.trans ha.1
  have he := (hw.line ha' hd.le (Moving.static hf.reg t) hs ht).inc
  rw [he]
  have hu := hw.motion hf ha' hd.le hk hs ht hT
  refine ⟨(abs_add_le ..).trans ?_,?_⟩
  · refine (add_le_add hu (hw.jump_sum_bound hf ht)).trans (le_of_eq ?_)
    unfold C; ring
  intro he'
  rw [hw.no_birth hT he',add_zero]
  exact hu

end Good
end StableHeat.Cut

