import StableHeat.Geometric.Compensation
import StableHeat.Dynkin.Mesh

/-! A bounded approximation by a difference of exponentials, with a
positive offset in the geometric mean. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open Jet (Vec)
variable {ι : Type*} {δ x y : ℝ}

def mval (δ x y : ℝ) := δ + (exp (-x) - exp (-(x+δ*y))) / δ
def value (x y : ℝ) := exp (-x)*y

lemma mval_pos (hd : 0 < δ) (x : ℝ) (hy : 0 ≤ y) : δ ≤ mval δ x y := by
  refine le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr
    (exp_le_exp.mpr (neg_le_neg ?_))) hd.le)
  exact le_add_of_nonneg_right (mul_nonneg hd.le hy)

lemma mval_le (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) : mval δ x y ≤ δ + y := by
  apply add_le_add_right
  rw [div_le_iff₀ hd,neg_add,exp_add]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(δ*y))) (exp_pos (-x)).le
  linarith only [hh,mul_le_of_le_one_left (mul_nonneg hd.le hy)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hx))]

lemma mval_limit {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hl : Tendsto c atTop (𝓝 0)) (x y) :
    Tendsto (fun n => mval (c n) x y) atTop (𝓝 (value x y)) := by
  have he := hl.add ((((Mesh.sec_cont.tendsto _).comp (hl.mul_const y)).mul_const y).const_mul
    (exp (-x)))
  simp only [zero_mul,Mesh.sec_zero,one_mul,zero_add] at he
  refine he.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply,mval,neg_add,exp_add]
  congr 1
  rw [eq_div_iff (hc n).ne']
  linarith only [congrArg (fun z => exp (-x)*z) (Mesh.sec_mul (c n*y))]

def test (δ : ℝ) (i k : ι) : Jet.Test ι :=
  Jet.Test.const δ + δ⁻¹ • (Jet.coordinate i 1 - Jet.coordinate i 1 * Jet.coordinate k δ)

lemma test_val (δ) (i k : ι) (z) : (test δ i k).val z = mval δ (z i) (z k) := by
  simp only [test,Jet.Test.add_val,Jet.Test.const_val,Jet.Test.smul_val,Jet.Test.sub_val,
    Jet.Test.mul_val,Jet.coordinate_val,one_mul,mval,neg_add,exp_add,div_eq_inv_mul]

lemma test_dir (δ) (i k : ι) (z j) :
    (test δ i k).dir z j =
      (-(exp (-z i)*j i)+exp (-(z i+δ*z k))*(j i+δ*j k))/δ := by
  simp only [test,Jet.Test.add_dir,Jet.Test.const_dir,Jet.Test.smul_dir,Jet.Test.sub_dir,
    Jet.Test.mul_dir,Jet.coordinate,neg_add,exp_add,div_eq_inv_mul]
  ring_nf

lemma test_rem (δ) (i k : ι) (z j) :
    (test δ i k).rem z j =
      (exp (-z i)*Poisson.κ (j i)-exp (-(z i+δ*z k))*Poisson.κ (j i+δ*j k))/δ := by
  rw [Jet.Test.rem,Jet.Test.diff,test_val,test_val,test_dir]
  simp only [mval,Pi.add_apply,Poisson.κ]
  rw [show z i+j i+δ*(z k+j k) = (z i+δ*z k)+(j i+δ*j k) by ring]
  simp only [neg_add,exp_add]
  ring

lemma test_generated [Fintype ι] (hd : 0 < δ) (i k : ι) : Jet.Generated (test δ i k) := by
  have hi := Jet.coordinate_generated i (c := 1) zero_le_one
  exact (Jet.Generated.const _).add ((hi.sub (hi.mul (Jet.coordinate_generated k hd.le))).scale _)

lemma test_lb (hd : 0 < δ) (i k : ι) (z) (hz : 0 ≤ z) : δ ≤ (test δ i k).val z := by
  rw [test_val]; exact mval_pos hd _ (hz k)

lemma root_test [Fintype ι] (hd : 0 < δ) (i k l m : ι) :
    Jet.Generated (geom (test δ i k) (test δ l m)) :=
  generated (test_generated hd _ _) (test_generated hd _ _) hd (test_lb hd _ _) (test_lb hd _ _)

variable {Z : Type*} [MeasurableSpace Z]

lemma mval_meas (δ : ℝ) {x y : Z → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun p => mval δ (x p) (y p) := by unfold mval; fun_prop
lemma gap_meas {x y u v : Z → ℝ} (hx : Measurable x) (hy : Measurable y)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun p => gap (x p) (y p) (u p) (v p) := by unfold gap; fun_prop

lemma test_meas (δ) (i k : ι) : Measurable (test δ i k).val := by
  rw [show (test δ i k).val = _ from funext (test_val δ i k)]
  exact mval_meas δ (measurable_pi_apply _) (measurable_pi_apply _)

end StableHeat.Geometric
