import StableHeat.Gap.Physical

/-! The distinguished odd state solves the same physical heat equation. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


open Heat

def Rapid (f : ℝ → ℝ) := ∀ d : ℝ, d < 1/2 → ∃ C > 0, ∀ x, |f x| ≤ C * exp (-d*x^2)

lemma Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (fun x => f x - g x) := by
  intro d hd
  obtain ⟨C,hC,h⟩ := hf d hd
  obtain ⟨B,hB,h'⟩ := hg d hd
  refine ⟨C+B,by positivity,fun x => (abs_sub _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h x) (h' x)

lemma Rapid.times (hf : Rapid f) (hg : ∀ x, |g x| ≤ C) :
    Rapid (fun x => g x * f x) := by
  intro d hd
  obtain ⟨B,hB,h⟩ := hf d hd
  have hp := (abs_nonneg _).trans (hg 0)
  refine ⟨(C+1)*B,by positivity,fun x => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul ((hg x).trans (by linarith)) (h x) (abs_nonneg _) (by positivity)

lemma Rapid.coord (hf : Rapid f) : Rapid (fun x => x * f x) := by
  intro d hd
  obtain ⟨b,hd',hb⟩ := exists_between hd
  have he := sub_pos.mpr hd'
  obtain ⟨B,hB,h⟩ := hf b hb
  refine ⟨(1+1/(b-d))*B,by positivity,fun x => ?_⟩
  have h₁ : |x| ≤ (1+1/(b-d))*exp ((b-d)*x^2) := by
    have h₂ : |x| ≤ 1 + x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    apply h₂.trans
    have h₃ := add_one_le_exp ((b-d)*x^2)
    have h₄ : 1 ≤ exp ((b-d)*x^2) := one_le_exp (by positivity)
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add h₄ ((le_div_iff₀ he).mpr (by linarith))
  rw [abs_mul]
  apply (mul_le_mul h₁ (h x) (abs_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add,show (b-d)*x^2 + -b*x^2 = -d*x^2 by ring]

lemma Rapid.bound (hf : Rapid f) : ∃ C > 0, ∀ x, |f x| ≤ C := by
  simpa using hf 0 (by norm_num)

lemma fast (h : Bounded V) (l : ℝ) (hf : Rapid f) :
    Rapid (fun x => 2*(V x-l)*f x) := by
  refine hf.times (C := 2*(V 0 + |l|)) ?_
  intro x
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h.bound _) le_rfl))
    (by norm_num)

variable (P : Profile a)

def dd (x : ℝ) := 2*(P.w x-p a)*P.F x - x*P.D x
def ddd (x : ℝ) := 2*(P.W x-(p a+1/2))*P.D x - x*dd P x

lemma dD (x) : HasDerivAt P.D (dd P x) x := by
  apply (P.ode x).congr_deriv
  rw [P.pow_eq,dd]; ring

lemma ddd_eq (x) : HasDerivAt (dd P) (ddd P x) x := by
  apply (((((P.dw x).sub_const (p a)).const_mul 2).mul (P.dF x)).sub
    ((hasDerivAt_id' x).mul (dD P x))).congr_deriv
  have hp := P.pos x
  simp only [ddd,Profile.W,Profile.U]
  field_simp
  ring

lemma fast_F : Rapid P.F := by
  intro d hd
  obtain ⟨C,hC,h⟩ := P.above (max (1/3) d) (lt_max_of_lt_left (by norm_num))
    (max_lt (by norm_num) hd)
  refine ⟨C,hC,fun x => ?_⟩
  rw [abs_of_pos (P.pos _)]
  exact (h x).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _))
      (sq_nonneg _))) hC.le)

lemma fast_D (he : Function.Even P.F) : Rapid P.D := by
  intro d hd
  obtain ⟨C,hC,h⟩ := (fast_F P).coord d hd
  refine ⟨C,hC,fun x => (P.D_bound he x).trans ?_⟩
  simpa only [abs_mul,abs_of_pos (P.pos x)] using h x

theorem odd_stationary (he : Function.Even P.F) : Stationary P.D P.W (p a + 1/2) := by
  have h₀ := fast_D P he
  have h₁ : Rapid (dd P) := (fast (P.w_bounded he) _ (fast_F P)).sub h₀.coord
  have h₂ : Rapid (ddd P) := (fast (profile_bounded P he) _ h₀).sub h₁.coord
  have hc := continuous_iff_continuousAt.mpr fun x => (dD P x).continuousAt
  have hc' := continuous_iff_continuousAt.mpr fun x => (ddd_eq P x).continuousAt
  have cw := P.continuous_W
  obtain ⟨C,hC,h⟩ := h₀.bound
  obtain ⟨B,hB,h'⟩ := h₁.bound
  obtain ⟨A,hA,h''⟩ := h₂.bound
  obtain ⟨D,hD,h₃⟩ := h₁.coord.bound
  refine ⟨⟨dd P,ddd P,dD P,ddd_eq P,by unfold ddd; fun_prop,
    C+B+A+D,by positivity,fun x => ?_⟩,?_⟩
  · exact ⟨(h x).trans (by linarith),(h' x).trans (by linarith),
      (h'' x).trans (by linarith),(h₃ x).trans (by linarith)⟩
  · intro x; dsimp [ddd]; ring

end StableHeat.Gap

