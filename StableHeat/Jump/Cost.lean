import StableHeat.Jump.Convex
import StableHeat.Bands.Budget

/-! Integration of quadratic/linear estimates against the full stable
branching measure by comparison with the Laplace remainder. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE
variable {a x b k : ℝ}

lemma cost_eq (hb : 0 < b) (hx : 0 ≤ x) : cost b x = b*Jet.cost (x/b) := by
  rw [cost,Jet.cost,Jet.cap]
  rcases le_total x b with h|h
  · rw [min_eq_right ((div_le_one hb).mpr h),
      min_eq_left ((div_le_iff₀ hb).mpr (by nlinarith))]
    field_simp
  · rw [min_eq_left ((one_le_div hb).mpr h),min_eq_right ((le_div_iff₀ hb).mpr (by nlinarith))]
    field_simp

lemma cost_budget (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hx : 0 ≤ x) :
    Budget (nu a) (fun l => cost b (x*l)) (16*x^a*b^(1-a)) := by
  have ht := div_nonneg hx hb.le
  have he : Budget (nu a) (fun l => Poisson.κ (x/b*l)) ((x/b)^a) :=
    ⟨ae_of_all _ fun _ => Poisson.κ_nn _,Ito.κ_int ha ht,(Levy.laplace ha ht).le⟩
  have hi := he.scale (by positivity : 0 ≤ b*16)
  have hu : b*16*(x/b)^a = 16*x^a*b^(1-a) := by
    rw [div_rpow hx hb.le,rpow_sub hb,rpow_one]; ring
  refine (hi.bigger hu.le).mono (by unfold cost; fun_prop) ((Levy.ae_pos a).mono
    fun _ hl => cost_nn hb.le (mul_nonneg hx hl.le)) ?_
  filter_upwards [Levy.ae_pos a] with l hl
  rw [cost_eq hb (mul_nonneg hx hl.le),mul_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (Ito.cost_κ (mul_nonneg ht hl.le)) hb.le

lemma doubled (ha : a ∈ Ioo (1:ℝ) 2) :
    (2:ℝ)^a ≤ 4 := by
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.2.le).trans_eq ?_
  norm_num

def factor (a b k : ℝ) := b^2 / k^(1+a)
lemma factor_nn (a b : ℝ) (hk : 0 ≤ k) : 0 ≤ factor a b k := by unfold factor; positivity
lemma factor_eq (a b) (hk : 0 < k) :
    factor a b k = (b/k)^2 * k^(1-a) := by
  rw [factor,rpow_add hk,rpow_sub hk,rpow_one,div_pow]
  have h := rpow_pos_of_pos hk a
  field_simp

lemma double_budget (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hx : 0 ≤ x) :
    Budget (nu a) (fun l => cost b (2*x*l)) (64*x^a*b^(1-a)) := by
  refine (cost_budget ha hb (by positivity : 0 ≤ 2*x)).bigger ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx]
  have h := mul_le_mul_of_nonneg_right (doubled ha)
    (mul_nonneg (rpow_nonneg hx a) (rpow_nonneg hb.le (1-a)))
  linarith only [h]

lemma directional_budget (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) (b e : ℝ) :
    Budget (nu a) (fun l => 8*(b/k)^2 * cost k |2*(e*l)|)
      (512*(|e|^a*factor a b k)) := by
  have hi := (double_budget ha hk (abs_nonneg e)).scale (by positivity : 0 ≤ 8*(b/k)^2)
  refine (hi.transfer ?_).bigger ?_
  · filter_upwards [Levy.ae_pos a] with l hl
    simp only [abs_mul,abs_of_pos hl,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  · rw [factor_eq _ _ hk]; exact le_of_eq (by ring)

end StableHeat.Jump
