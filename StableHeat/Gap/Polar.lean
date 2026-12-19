import StableHeat.Gap.Green

/-! Orthogonal projection and polarization of the quadratic form. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


lemma dot_self (f) : dot f f = normSq f := by simp [dot,normSq,sq]

lemma dot_symm (f g) : dot f g = dot g f := by simp only [dot,mul_comm]

lemma cross_symm (V f v g w) : cross V f v g w = cross V g w f v := by
  ext x
  simp only [cross,mul_comm]

lemma cross_self (V f v) : (∫ x, cross V f v f v x ∂m) = cost V f v := by
  simp only [cross,cost,integrand,sq]

lemma cost_eigen (he : Eigen V l g w) (h : H1 g w) : cost V g w = l * normSq g := by
  simpa only [cross_self,dot_self] using he g w h

lemma orthogonal (h : H1 f v) (k : H1 g w) (he : Eigen V b f v)
    (he' : Eigen V l g w) (hn : b ≠ l) : dot f g = 0 := by
  have h₁ := he g w k
  rw [cross_symm,dot_symm,he' f v h] at h₁
  exact (mul_eq_mul_right_iff.mp h₁).resolve_left hn.symm

def minus (f : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) := f x - c * g x

lemma minus_mem (hf : MemLp f 2 m) (hg : MemLp g 2 m) (c : ℝ) :
    MemLp (minus f c g) 2 m :=
  hf.sub (hg.const_mul c)

lemma minus_dot (hf : MemLp f 2 m) (hg : MemLp g 2 m) (c : ℝ) :
    dot (minus f c g) g = dot f g - c*normSq g := by
  simp only [dot,minus,sub_mul,mul_assoc,integral_sub
    (prod_int hf hg) ((prod_int hg hg).const_mul c),integral_const_mul,normSq,sq]

lemma minus_norm (hf : MemLp f 2 m) (hg : MemLp g 2 m) (c : ℝ) :
    normSq (minus f c g) = normSq f + c^2*normSq g - 2*c*dot f g := by
  have h (x) : minus f c g x ^ 2 = f x^2 + c^2*g x^2 - 2*c*(f x*g x) := by
    unfold minus; ring
  unfold normSq dot
  simp_rw [h]
  rw [integral_sub (f := fun x => f x ^ 2 + c^2 * g x^2) ((square_int hf).add ((square_int hg).const_mul (c^2)))
      ((prod_int hf hg).const_mul (2*c)),integral_add (square_int hf)
      ((square_int hg).const_mul (c^2)),integral_const_mul,integral_const_mul]

lemma minus_cost (hV : Bounded V) (hf : H1 f v) (hg : H1 g w)
    (he : Eigen V l g w) (c : ℝ) :
    cost V (minus f c g) (minus v c w) =
      cost V f v + c^2 * cost V g w - 2*c*(l*dot f g) := by
  have eq (x) : integrand V (minus f c g) (minus v c w) x =
      integrand V f v x + c^2 * integrand V g w x - 2*c*cross V f v g w x := by
    unfold integrand minus cross; ring
  have hi := integrable_cost hV hf.f_mem hf.v_mem
  have hj := integrable_cost hV hg.f_mem hg.v_mem
  have hk := cross_int hV hf.f_mem hf.v_mem hg.f_mem hg.v_mem
  unfold cost
  simp_rw [eq]
  rw [integral_sub (f := fun x => integrand V f v x + c^2*integrand V g w x) (hi.add (hj.const_mul (c^2))) (hk.const_mul (2*c)),
    integral_add hi (hj.const_mul (c^2)),integral_const_mul,integral_const_mul,he f v hf]

def residual (g f : ℝ → ℝ) : ℝ := normSq f - (dot f g)^2

lemma residual_eq (hf : MemLp f 2 m) (hg : MemLp g 2 m) (hu : normSq g = 1) :
    residual g f = normSq (minus f (dot f g) g) := by
  rw [minus_norm hf hg,hu,residual]; ring

lemma residual_min (hf : MemLp f 2 m) (hg : MemLp g 2 m) (hu : normSq g = 1) (c : ℝ) :
    residual g f ≤ normSq (minus f c g) := by
  rw [minus_norm hf hg,hu,residual]; nlinarith [sq_nonneg (c-dot f g)]

lemma residual_nn (hf : MemLp f 2 m) (hg : MemLp g 2 m) (hu : normSq g = 1) :
    0 ≤ residual g f := by
  rw [residual_eq hf hg hu,normSq]; exact integral_nonneg fun _ => sq_nonneg _

end StableHeat.Gap

