import StableHeat.Poisson.Noise

/-!
# Value and first variation of a function on a finite orthant

We only need the two functions in the first jet, their linear algebra
and bounds on the Taylor remainder. The argument will derive the
stochastic identity from exponential tests by operations on these data.
-/
noncomputable section
namespace StableHeat.Jet
open Set Real Filter Topology
variable {ι : Type*}

abbrev Vec (ι : Type*) := ι → ℝ

structure Test (ι : Type*) where
  val : Vec ι → ℝ
  dir : Vec ι → Vec ι → ℝ

namespace Test
variable {F G : Test ι} {x j : Vec ι} {c : ℝ}

def const (c : ℝ) : Test ι := ⟨fun _ => c,fun _ _ => 0⟩
instance : Add (Test ι) := ⟨fun F G => ⟨fun x => F.val x + G.val x,fun x j => F.dir x j + G.dir x j⟩⟩
instance : SMul ℝ (Test ι) := ⟨fun c F => ⟨fun x => c*F.val x,fun x j => c*F.dir x j⟩⟩
instance : Neg (Test ι) := ⟨fun F => (-1:ℝ) • F⟩
instance : Sub (Test ι) := ⟨fun F G => F + -G⟩
instance : Mul (Test ι) := ⟨fun F G => ⟨fun x => F.val x * G.val x,
  fun x j => F.val x * G.dir x j + G.val x * F.dir x j⟩⟩

def diff (F : Test ι) (x j : Vec ι) := F.val (x+j) - F.val x
def rem (F : Test ι) (x j : Vec ι) := F.diff x j - F.dir x j

@[simp] lemma const_val (c : ℝ) (x : Vec ι) : (const c).val x = c := rfl
@[simp] lemma const_dir (c : ℝ) (x j : Vec ι) : (const c).dir x j = 0 := rfl
@[simp] lemma add_val (F G : Test ι) (x) : (F+G).val x = F.val x + G.val x := rfl
@[simp] lemma add_dir (F G : Test ι) (x j) : (F+G).dir x j = F.dir x j + G.dir x j := rfl
@[simp] lemma smul_val (c : ℝ) (F : Test ι) (x) : (c • F).val x = c*F.val x := rfl
@[simp] lemma smul_dir (c : ℝ) (F : Test ι) (x j) : (c • F).dir x j = c*F.dir x j := rfl
@[simp] lemma neg_val (F : Test ι) (x) : (-F).val x = -(F.val x) := neg_one_mul _
@[simp] lemma neg_dir (F : Test ι) (x j) : (-F).dir x j = -(F.dir x j) := neg_one_mul _
@[simp] lemma sub_val (F G : Test ι) (x) : (F-G).val x = F.val x - G.val x := by
  change F.val x + (-G).val x = _
  rw [neg_val,sub_eq_add_neg]
@[simp] lemma sub_dir (F G : Test ι) (x j) : (F-G).dir x j = F.dir x j - G.dir x j := by
  change F.dir x j + (-G).dir x j = _
  rw [neg_dir,sub_eq_add_neg]
@[simp] lemma mul_val (F G : Test ι) (x) : (F*G).val x = F.val x * G.val x := rfl
@[simp] lemma mul_dir (F G : Test ι) (x j) :
    (F*G).dir x j = F.val x * G.dir x j + G.val x * F.dir x j := rfl

@[ext] lemma ext {F G : Test ι} (h : ∀ x, F.val x = G.val x)
    (k : ∀ x j, F.dir x j = G.dir x j) : F = G := by
  cases F; cases G; simp only [Test.mk.injEq]; exact ⟨funext h,funext fun x => funext (k x)⟩

lemma mul_comm (F G : Test ι) : F*G = G*F := by
  ext <;> simp only [mul_val,mul_dir] <;> ring
lemma add_mul (F G H : Test ι) : (F+G)*H = F*H+G*H := by
  ext <;> simp only [add_val,mul_val,add_dir,mul_dir] <;> ring
lemma smul_mul (c : ℝ) (F G : Test ι) : (c • F)*G = c • (F*G) := by
  ext <;> simp only [smul_val,mul_val,smul_dir,mul_dir] <;> ring

lemma rem_add (F G : Test ι) (x j) : (F+G).rem x j = F.rem x j + G.rem x j := by
  simp only [rem,diff,add_dir,add_val]; ring
lemma rem_smul (c : ℝ) (F : Test ι) (x j) : (c • F).rem x j = c * F.rem x j := by
  simp only [rem,diff,smul_dir,smul_val]; ring
lemma rem_mul (F G : Test ι) (x j) : (F*G).rem x j =
    F.val x*G.rem x j + G.val x*F.rem x j + F.diff x j * G.diff x j := by
  simp only [rem,diff,mul_dir,mul_val]; ring

structure Converges (p : ℕ → Test ι) (F : Test ι) : Prop where
  value : ∀ x, 0 ≤ x → Tendsto (fun n => (p n).val x) atTop (𝓝 (F.val x))
  deriv : ∀ x, 0 ≤ x → ∀ j, Tendsto (fun n => (p n).dir x j) atTop (𝓝 (F.dir x j))

variable {p : ℕ → Test ι}

lemma Converges.remainder (h : Converges p F) (hx : 0 ≤ x) (hj : 0 ≤ j) :
    Tendsto (fun n => (p n).rem x j) atTop (𝓝 (F.rem x j)) :=
  ((h.value _ (add_nonneg hx hj)).sub (h.value _ hx)).sub (h.deriv _ hx _)

lemma Converges.mul (h : Converges p F) (G : Test ι) :
    Converges (fun n => p n * G) (F * G) :=
  ⟨fun _ hx => (h.value _ hx).mul_const _,fun _ hx j =>
    ((h.value _ hx).mul_const _).add ((h.deriv _ hx j).const_mul _)⟩

end Test

def cap (x : ℝ) := min 1 x
def cost (x : ℝ) := cap x * x

lemma cap_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ cap x := le_min zero_le_one h
lemma cost_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ cost x := mul_nonneg (cap_nn h) h
lemma cap_le (x : ℝ) : cap x ≤ x := min_le_right _ _
lemma cap_one (x : ℝ) : cap x ≤ 1 := min_le_left _ _
lemma cap_sq {x : ℝ} (h : 0 ≤ x) : cap x * cap x ≤ cost x :=
  mul_le_mul_of_nonneg_left (cap_le x) (cap_nn h)
lemma cost_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : cost x ≤ cost y :=
  mul_le_mul (min_le_min_left _ hy) hy hx (cap_nn (hx.trans hy))
lemma cost_le {x : ℝ} (hx : 0 ≤ x) : cost x ≤ x := mul_le_of_le_one_left hx (cap_one _)
lemma cost_sq {x : ℝ} (hx : 0 ≤ x) : cost x ≤ x^2 :=
  (mul_le_mul_of_nonneg_right (cap_le _) hx).trans_eq (sq x).symm
lemma cost_scale {x C : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ C) :
    cost (C*x) ≤ (C+C^2)*cost x := by
  unfold cost cap
  rcases le_total 1 x with he|he
  · rw [min_eq_left he,one_mul]
    refine (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx
  · rw [min_eq_right he]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    nlinarith [mul_nonneg hc (sq_nonneg x)]

end StableHeat.Jet
