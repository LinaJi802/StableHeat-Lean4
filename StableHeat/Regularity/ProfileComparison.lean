import StableHeat.Heat.Slopes

noncomputable section
namespace StableHeat.Rigidity
open Set Real MeasureTheory Filter Topology Heat
variable {a x y t s A B C d b : ℝ} {f g h w u v : ℝ → ℝ}

/-- Positive classical solution of the profile equation. Neither monotonicity
nor symmetry nor a lower bound is part of the definition. -/
structure Solves (a : ℝ) (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  df : ∀ x, HasDerivAt f (deriv f x) x
  dd : ∀ x, HasDerivAt (deriv f) (2*f x^a - 2*p a*f x - x*deriv f x) x

def gaussianBound (f : ℝ → ℝ) (C : ℝ) := ∀ x, f x ≤ C * exp (-(1/4)*x^2)
def wr (f g : ℝ → ℝ) (x : ℝ) :=
  exp (x^2/2)*(deriv f x*g x - f x*deriv g x)
def relative (f g : ℝ → ℝ) (x : ℝ) := (f x - g x)/(f x + g x)
def weightPair (f g : ℝ → ℝ) (x : ℝ) := exp (x^2/2)*(f x+g x)^2

lemma of_profile (P : Profile a) : Solves a P.F := by
  have he : deriv P.F = P.D := funext fun x => (P.dF x).deriv
  refine ⟨P.pos,fun x => ?_,fun x => ?_⟩
  · rw [he]; exact P.dF _
  rw [he]
  exact P.ode _

lemma inverse_gaussian (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t^2/2)) (x*exp (x^2/2)) x := by
  convert Shooting.dexp_quad (1/2) x using 1
  · funext z
    ring_nf
  · ring_nf

lemma wr_derivative (hf : Solves a f) (hg : Solves a g) (x) :
    HasDerivAt (wr f g)
      (2 * exp (x^2/2) * f x * g x * (f x^(a-1) - g x^(a-1))) x := by
  apply ((inverse_gaussian x).mul
    (((hf.dd x).mul (hg.df x)).sub ((hf.df x).mul (hg.dd x)))).congr_deriv
  have hr (q : ℝ) (hq : 0 < q) : q^a = q^(a-1) * q := by
    rw [← rpow_add_one hq.ne',sub_add_cancel]
  simp only [hr _ (hf.pos x),hr _ (hg.pos x),Pi.mul_apply,Pi.sub_apply]
  ring

lemma weight_pos (hf : Solves a f) (hg : Solves a g) (x) : 0 < weightPair f g x :=
  mul_pos (exp_pos _) (pow_pos (add_pos (hf.pos _) (hg.pos _)) 2)

lemma relative_derivative (hf : Solves a f) (hg : Solves a g) (x) :
    HasDerivAt (relative f g) (2 * wr f g x / weightPair f g x) x := by
  apply (((hf.df x).sub (hg.df x)).div ((hf.df x).add (hg.df x))
    (add_pos (hf.pos x) (hg.pos x)).ne').congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,wr,weightPair]
  have := add_pos (hf.pos x) (hg.pos x)
  field_simp
  ring

lemma relative_bound (hf : Solves a f) (hg : Solves a g) (x) :
    relative f g x ^ 2 ≤ 1 := by
  have h := add_pos (hf.pos x) (hg.pos x)
  rw [relative,div_pow,div_le_iff₀ (pow_pos h _)]
  linarith only [mul_pos (hf.pos x) (hg.pos x)]

lemma weight_bound (hf : Solves a f) (hg : Solves a g)
    (hA : gaussianBound f A) (hB : gaussianBound g B) (x) :
    weightPair f g x ≤ (A+B)^2 := by
  have he : f x + g x ≤ (A+B)*exp (-(1/4)*x^2) := by
    rw [add_mul]
    exact add_le_add (hA x) (hB x)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_pos (hf.pos x) (hg.pos x)).le he 2) (exp_pos (x^2/2)).le).trans_eq ?_
  rw [mul_pow,mul_left_comm, sq (exp _),← exp_add,← exp_add,
    show x^2/2 + (-(1/4)*x^2 + -(1/4)*x^2) = 0 by ring,exp_zero,mul_one]

lemma order_product_pos (ha : 1 < a) (hx : 0 < x) (hy : 0 < y) (he : x ≠ y) :
    0 < (x^(a-1)-y^(a-1)) * ((x-y)/(x+y)) := by
  rcases lt_or_gt_of_ne he with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow hx.le h (sub_pos.mpr ha)))
      (div_neg_of_neg_of_pos (sub_neg.mpr h) (add_pos hx hy))
  exact mul_pos (sub_pos.mpr (rpow_lt_rpow hy.le h (sub_pos.mpr ha)))
    (div_pos (sub_pos.mpr h) (add_pos hx hy))

lemma order_product_nn (ha : 1 < a) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x^(a-1)-y^(a-1)) * ((x-y)/(x+y)) := by
  by_cases h : x = y
  · simp [h]
  exact (order_product_pos ha hx hy h).le

end StableHeat.Rigidity
