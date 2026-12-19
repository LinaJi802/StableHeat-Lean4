import StableHeat.Ordered.Loss
import StableHeat.Levy.Dilation

/-! The loss in a jump and the extra cost of changing the background test. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def weight (k x z : ℝ) := k*(1-exp (-(x*z)))
def charge (b k v x z : ℝ) := exp (-(v*z)) * loss b (weight k x z)
def extra (b k v x y z : ℝ) :=
  (exp (-(v*z))-exp (-(y*z))) * gain b (weight k x z)
def price (a b k v x : ℝ) := ∫ z, charge b k v x z ∂nu a
def fee (a b k v x y : ℝ) := ∫ z, extra b k v x y z ∂nu a

lemma jump_small (hx : 0 ≤ x) : 1-exp (-x) ∈ Icc 0 x :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)),by linarith [add_one_le_exp (-x)]⟩

lemma weight_bd (hk : 0 ≤ k) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    weight k x z ∈ Icc 0 (k*x*z) := by
  have he := jump_small (mul_nonneg hx hz)
  rw [mul_assoc]
  exact ⟨mul_nonneg hk he.1,mul_le_mul_of_nonneg_left he.2 hk⟩

lemma charge_nn (hb : Mode b) (hk : 0 ≤ k) (hx : 0 ≤ x) (v) (hz : 0 ≤ z) :
    0 ≤ charge b k v x z :=
  mul_nonneg (exp_pos _).le (loss_nn hb (weight_bd hk hx hz).1)

lemma charge_bound (hb : Mode b) (hk : 0 ≤ k) (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    charge b k v x z ≤ 16 * κ (k*x*z) := by
  have he := weight_bd hk hx hz
  exact (mul_le_of_le_one_left (loss_nn hb he.1)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz)))).trans
    ((loss_cost hb he.1).trans ((Jet.cost_mono he.1 he.2).trans (Ito.cost_κ (by positivity))))

lemma charge_int (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : 0 ≤ x) : Integrable (charge b k v x) (nu a) := by
  refine ((Ito.κ_int ha (mul_nonneg hk hx)).const_mul 16).mono'
    (show Measurable (charge b k v x) from by unfold charge loss gain weight; fun_prop).aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (charge_nn hb hk hx v hz.le)]
  exact charge_bound hb hk hv hx hz.le

lemma price_nn (a) (hb : Mode b) (hk : 0 ≤ k) (v) (hx : 0 ≤ x) :
    0 ≤ price a b k v x :=
  integral_nonneg_of_ae ((Levy.ae_pos a).mono fun _ hz => charge_nn hb hk hx v hz.le)

lemma price_bd (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    price a b k v x ≤ 16 * (k*x)^a := by
  have hp := mul_nonneg hk hx
  refine (integral_mono_ae (charge_int ha hb hk hv hx) ((Ito.κ_int ha hp).const_mul 16)
    ((Levy.ae_pos a).mono fun z hz => charge_bound hb hk hv hx hz.le)).trans_eq ?_
  rw [integral_const_mul]
  exact congrArg (fun r : ℝ => 16*r) (Levy.laplace ha hp)

def diffExp (v y z : ℝ) := z*(exp (-(v*z))-exp (-(y*z)))
lemma first_int (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    Integrable (fun z => z*(1-exp (-(v*z)))) (nu a) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  apply Integrable.of_integral_ne_zero
  rw [Levy.first ha hv.le]
  have := zero_lt_one.trans ha.1; positivity

lemma diff_int (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    Integrable (diffExp v y) (nu a) ∧
      (∫ z, diffExp v y z ∂nu a) = a*(y^(a-1)-v^(a-1)) := by
  rw [show diffExp v y = fun z => z*(1-exp (-(y*z)))-z*(1-exp (-(v*z))) by
    funext z; unfold diffExp; ring,integral_sub (first_int ha hy) (first_int ha hv),
      Levy.first ha hy,Levy.first ha hv,mul_sub]
  exact ⟨(first_int ha hy).sub (first_int ha hv), rfl⟩

lemma extra_bound (hb : Mode b) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : v ≤ y) (hz : 0 ≤ z) :
    extra b k v x y z ∈ Icc 0 (b*k*x*diffExp v y z) := by
  have hw := weight_bd hk hx hz
  have hh := sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy hz)))
  refine ⟨mul_nonneg hh (gain_nn hb hw.1),?_⟩
  exact (mul_le_mul_of_nonneg_left ((concave hb (by linarith [hw.1])).trans
    (mul_le_mul_of_nonneg_left hw.2 hb.pos.le)) hh).trans_eq (by unfold diffExp; ring)

lemma fee_bound (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : v ≤ y) :
    Integrable (extra b k v x y) (nu a) ∧
    fee a b k v x y ∈ Icc 0 (b*k*x*(a*(y^(a-1)-v^(a-1)))) := by
  obtain ⟨hi,he⟩ := diff_int ha hv (hv.trans hy)
  have hi' := hi.const_mul (b*k*x)
  have hb' := (Levy.ae_pos a).mono fun _ hz => extra_bound hb hk hx hy hz.le
  have hj : Integrable (extra b k v x y) (nu a) := by
    refine hi'.mono' (show Measurable (extra b k v x y) by
      unfold extra gain weight; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hb'] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2
  exact ⟨hj,integral_nonneg_of_ae (hb'.mono fun _ hz => hz.1),
    (integral_mono_ae hj hi' (hb'.mono fun _ hz => hz.2)).trans_eq
      (by rw [integral_const_mul,he])⟩

end StableHeat.Growth
