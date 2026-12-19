import StableHeat.Force.Local

/-! Exact numerical slack in the choice of scales. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {n M : ℝ}

def tick (n : ℝ) := n/1000000
def first (z n : ℝ) := z*exp (-4*n)
def cutoff (z n : ℝ) := z*exp (-n/100)
def late (h n : ℝ) := h*exp (-(103/100)*n)
def speed (a n t : ℝ) := exp (990*tick n)*t^(-p a)
def demand (a n t : ℝ) := exp (1000*tick n)*t^(-p a)
def excess (a n t : ℝ) := exp (-5*n)*t^(-p a)
def narrow (a n t : ℝ) := exp (-999*tick n)*t^p a
def width : ℝ := 100000000

lemma tick_pos (hn : 0 < n) : 0 < tick n := by unfold tick; positivity
lemma first_pos (hz : 0 < z) (n) : 0 < first z n := mul_pos hz (exp_pos _)
lemma cutoff_pos (hz : 0 < z) (n) : 0 < cutoff z n := mul_pos hz (exp_pos _)
lemma late_pos (hh : 0 < h) (n) : 0 < late h n := mul_pos hh (exp_pos _)
lemma speed_pos (a n) (ht : 0 < t) : 0 < speed a n t := by unfold speed; positivity
lemma demand_pos (a n) (ht : 0 < t) : 0 < demand a n t := by unfold demand; positivity
lemma excess_pos (a n) (ht : 0 < t) : 0 < excess a n t := by unfold excess; positivity
lemma narrow_pos (a n) (ht : 0 < t) : 0 < narrow a n t := by unfold narrow; positivity

lemma exp_eventually (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, C ≤ exp (c*n) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually (eventually_ge_atTop C)

lemma vanishes (hc : c < 0) : Tendsto (fun n : ℝ => exp (c*n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul,neg_neg,id] using
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hc))
lemma vanishes_mul (hc : c < 0) :
    Tendsto (fun n : ℝ => n*exp (c*n)) atTop (𝓝 0) := by
  simpa only [neg_neg,rpow_one] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-c) (neg_pos.mpr hc)

lemma tick_eventually (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, C ≤ exp (tick n) := by
  simpa only [tick,div_eq_inv_mul] using exp_eventually
    (by norm_num : 0 < (1000000:ℝ)⁻¹) C
lemma beats_linear : ∀ᶠ n : ℝ in atTop, n ≤ exp (tick n) := by
  filter_upwards [(vanishes_mul (by norm_num : -((1000000:ℝ)⁻¹) < 0)).eventually
    (gt_mem_nhds zero_lt_one)] with n hn
  change n * exp (-((1000000:ℝ)⁻¹)*n) < 1 at hn
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _),← div_eq_inv_mul] at hn
  exact hn.le

lemma negative_cancel (ht : 0 < t) (b : ℝ) : t^(-b)*t^b = 1 := by
  rw [← rpow_add ht,neg_add_cancel,rpow_zero]

lemma ratio_scale (ha : a ∈ Ioo (1:ℝ) 2) (hl : 19/10 ≤ a)
    (hn : 0 ≤ n) (hh : 0 < h) (ht : late h n ≤ t) :
    t^(-p a)*h^p a ≤ exp (23/20*n) := by
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (late_pos hh n) ht
    (neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le))) (rpow_nonneg hh.le _)).trans ?_
  rw [late,mul_rpow hh.le (exp_pos _).le,mul_right_comm,negative_cancel hh,one_mul,
    ← exp_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (small_p hl) hn,hn]

lemma rate_scale (ha : a ∈ Ioo (1:ℝ) 2) (hl : 19/10 ≤ a) (hn : 0 ≤ n) (ht : 0 < t) :
    rateFactor a (speed a n t) ≤ 2 / floorRate a * exp (-891*tick n) * t := by
  have hp := floor_pos ha
  rw [rateFactor,speed,mul_rpow (exp_pos _).le (rpow_nonneg ht.le _),← rpow_mul ht.le,
    show -p a*(1-a)=1 by linarith only [p_mul ha.1],rpow_one,← exp_mul,← div_mul_eq_mul_div, mul_assoc (2 / floorRate a)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ht.le) (by positivity)
  have hh : 0 ≤ tick n := div_nonneg hn (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hl hh]

end StableHeat.Growth
