import StableHeat.Wake.Return

/-! Exact costs for affine reciprocal rates. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


def reciprocal (D k T r : ℝ) := 1/(D+k*(T-r))

lemma reciprocal_blame (hk : 0 < k) (hst : s ≤ t) (hd : 0 < D+k*(T-t)) :
    Budget (volume.restrict (Ioc s t)) (reciprocal D k T)
      (1/k * log ((D+k*(T-s))/(D+k*(T-t)))) := by
  have hp (r) (hr : r ≤ t) : 0 < D+k*(T-r) :=
    hd.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hk.le))
  have hf : ContinuousOn (reciprocal D k T) (Icc s t) :=
    (continuousOn_const (c := (1:ℝ))).div
      (show ContinuousOn (fun r => D+k*(T-r)) (Icc s t) by fun_prop)
      (fun _ hr => (hp _ hr.2).ne')
  let f := fun r => -(1/k)*log (D+k*(T-r))
  have hg (r) (hr : r ≤ t) : HasDerivAt f (reciprocal D k T r) r := by
    apply (((((hasDerivAt_id' r).const_sub T).const_mul k).const_add D).log
      (hp _ hr).ne').const_mul (-(1/k)) |>.congr_deriv
    unfold reciprocal
    field_simp
  have hc : ContinuousOn f (Icc s t) :=
    fun r hr => (hg r hr.2).continuousAt.continuousWithinAt
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hst
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hc
    (fun r hr => hg r hr.2.le) hi
  rw [intervalIntegral.integral_of_le hst] at he
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
    (one_div_pos.mpr (hp _ hr.2)).le,(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi,?_⟩
  rw [he,log_div (hp _ hst).ne' hd.ne']
  unfold f; exact le_of_eq (by ring)

def distant (a n T : ℝ) (r : ℝ) := earlyRate a n * (1/(T-r))
def recent (a n T t : ℝ) := reciprocal ((startCap a n (T-t))^(1-a)) (a-1) t
def cutTime (n T t : ℝ) := T-(T-t)*exp (tick n)

lemma far_budget (hn : 0 < n) (hh : 0 < h) (hst : s ≤ t)
    (hs : T-s ≤ h) (ht : late h n ≤ T-t) :
    Budget (volume.restrict (Ioc s t)) (distant a n T) (earlyRate a n * (2*n)) := by
  have hv := (late_pos hh n).trans_le ht
  have hu := reciprocal_blame (D := 0) (T := T) zero_lt_one hst (by simpa using hv)
  unfold reciprocal at hu
  simp only [zero_add,one_mul,div_one] at hu
  refine (hu.scale (early_pos a n).le).bigger (mul_le_mul_of_nonneg_left ?_ (early_pos a n).le)
  rw [log_le_iff_le_exp (div_pos (by linarith) hv),div_le_iff₀ hv]
  apply hs.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [late,mul_left_comm,← exp_add]
  exact le_mul_of_one_le_right hh.le (one_le_exp_iff.mpr (by linarith))

lemma far_free (ha : a ∈ Ioo (1:ℝ) 2) : ∀ᶠ n : ℝ in atTop, earlyRate a n*(2*n) ≤ 1 := by
  have hp := rho_pos ha
  let c := -(ρ a (Lambda a)/4)/1000000*(a-1)
  have hc : c < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (neg_neg_of_pos (by positivity)) (by norm_num)) (sub_pos.mpr ha.1)
  filter_upwards [(vanishes_mul hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn
  change n*exp (c*n) < 1/2 at hn
  rw [earlyRate,decay,← exp_mul,tick,show -(ρ a (Lambda a)/4)*(n/1000000)*(a-1) = c*n
    by unfold c; ring]
  linarith

end StableHeat.Growth
