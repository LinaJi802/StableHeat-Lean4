import StableHeat.Geometric.Profiles
import StableHeat.Levy.Dilation

/-! Scaling of pre-jump pairings and of the jump vector, at one mark. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
variable {a h c : ℝ} {b : ℝ → ℝ}

def rescale (a h x : ℝ) (b : ℝ → ℝ) := fun z => h^(-γ a)*b (x+√h*z)
def markScale (a h : ℝ) := h^(3/(2*a))
def mark (a h x : ℝ) (z : ℝ × ℝ) := (x+√h*z.1,markScale a h*z.2)
def kernel (e h x : ℝ) (φ : ℝ → ℝ) := fun y => shape e φ h (y-x)

lemma kernel_at (hh : 0 < h) (e x : ℝ) (φ : ℝ → ℝ) (z) :
    kernel e h x φ (x+√h*z) = h^(-e)*φ z := by
  rw [kernel,shape,add_sub_cancel_left,mul_div_cancel_left₀ _ (sqrt_pos.mpr hh).ne']

lemma pair_scale (hh : 0 < h) (a e x) (b φ) :
    pair b (kernel e h x φ) = h^(p a-e) * pair (rescale a h x b) φ := by
  rw [pair,Levy.affine_integral (sqrt_pos.mpr hh) x,pair,← integral_const_mul,
    ← integral_const_mul]
  have he : √h*h^(-e) = h^(p a-e)*h^(-γ a) := by
    rw [sqrt_eq_rpow,← rpow_add hh,← rpow_add hh]
    congr 1; unfold γ; ring
  apply integral_congr_ae
  filter_upwards with z
  rw [kernel_at hh,rescale]
  linear_combination b (x+√h*z)*φ z * he

lemma root_scale (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) {v : ℝ} (hv : 0 ≤ v) :
    Dynkin.root a v * markScale a h = h^(p a) * Dynkin.root a (h^(-γ a)*v) := by
  have ha0 := zero_lt_one.trans ha.1
  have he : 3/(2*a) = p a + -γ a*(1/a) := by
    rw [← (scaling_identities ha (l := 0)).2.2.2.1]
    field_simp
    ring
  rw [Dynkin.root,Dynkin.root,markScale,mul_rpow (rpow_nonneg hh.le _) hv,
    ← rpow_mul hh.le,← mul_assoc,← rpow_add hh,he,mul_comm]

lemma hit_scale (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : ∀ y, 0 ≤ b y) (e x φ z) :
    hit a (kernel e h x φ) b (mark a h x z) =
      h^(p a-e) * hit a φ (rescale a h x b) z := by
  simp only [hit,mark,kernel_at hh,rescale]
  rw [rpow_sub hh,rpow_neg hh.le]
  have he := root_scale ha hh (hb (x+√h*z.1))
  simp only [rpow_neg hh.le] at he ⊢
  simp only [div_eq_mul_inv]
  linear_combination (h^e)⁻¹ * φ z.1 * z.2 * he

lemma homogeneous (hc : 0 < c) (x y u v : ℝ) :
    gap (c*x) (c*y) (c*u) (c*v) = c * gap x y u v := by
  simp only [gap,sqrt_mul hc.le]
  have he (w z) : √c*√w*(√c*√z) = c*(√w*√z) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hc.le]
  rw [he,he,← mul_sub,mul_pow]
  have hd : 2*(√c*√x)*(√c*√y) = c*(2*√x*√y) := by rw [mul_assoc,he]; ring
  rw [hd,pow_two,mul_assoc c c, mul_div_mul_left _ _ hc.ne',mul_div_assoc]

lemma toll_scale (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (E : Ground a) {d : ℝ → ℝ}
    (hb : ∀ y, 0 ≤ b y) (hd : ∀ y, 0 ≤ d y) (x z) :
    toll a (kernel (p a) h x (F a)) (kernel (Lambda a+1/2) h x (G E)) b d (mark a h x z) =
      h^(-ρ a (Lambda a)) * toll a (F a) (G E) (rescale a h x b) (rescale a h x d) z := by
  have he : p a-(Lambda a+1/2) = -ρ a (Lambda a) := by unfold ρ; ring
  simp only [toll,defect,m,coords,spike,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true,
    pair_scale hh a,hit_scale ha hh hb,hit_scale ha hh hd,he,sub_self,rpow_zero,one_mul,
    ← mul_add,value]
  simp only [mul_left_comm (exp _) (h^(-ρ a (Lambda a)))]
  exact homogeneous (rpow_pos_of_pos hh _) _ _ _ _

end StableHeat.Geometric
