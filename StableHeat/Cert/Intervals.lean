import StableHeat.Cert.Compute
import StableHeat.Cert.Taylor

/-!
# Outward rounding and interval arithmetic

The raw relation brackets a number in integer units. `Holds` applies
the fixed denominator 10^76. Every quotient used below rounds outwards.
-/
noncomputable section
namespace StableHeat.Cert
open Set

lemma scale_pos : 0 < scale := by norm_num [scale]
lemma scale_pos_real : (0:ℝ) < scale := by exact_mod_cast scale_pos
lemma stride_eq : (stride:ℝ) = step * scale := by norm_num [stride,step,scale]

namespace I
def Brackets (e : I) (x : ℝ) : Prop := (e.lo:ℝ) ≤ x ∧ x ≤ (e.hi:ℝ)
def Holds (e : I) (x : ℝ) : Prop := e.Brackets (x*scale)
def Inner (e : I) (x : ℝ) : Prop := (e.lo:ℝ) < x*scale ∧ x*scale < (e.hi:ℝ)

variable {e f : I} {x y : ℝ}

lemma Inner.holds (h : e.Inner x) : e.Holds x := ⟨h.1.le,h.2.le⟩

lemma pt_holds {k : ℤ} (h : (k:ℝ) = x*scale) : (pt k).Holds x := ⟨h.le,h.ge⟩

lemma zero_holds : zero.Holds 0 := pt_holds (by simp)
lemma one_holds : one.Holds 1 := pt_holds (by simp)
lemma step_holds : (pt stride).Holds step := pt_holds stride_eq

lemma Brackets.add (hx : e.Brackets x) (hy : f.Brackets y) :
    (e.add f).Brackets (x+y) := by
  simp only [Brackets,I.add,Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Holds.add (hx : e.Holds x) (hy : f.Holds y) : (e.add f).Holds (x+y) := by
  rw [Holds,add_mul]
  exact Brackets.add hx hy

lemma Holds.sub (hx : e.Holds x) (hy : f.Holds y) : (e.sub f).Holds (x-y) := by
  simp only [Holds,Brackets,I.sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

lemma Holds.twice (hx : e.Holds x) : e.twice.Holds (2*x) := by
  simp only [Holds,Brackets,I.twice,Int.cast_mul,Int.cast_ofNat,mul_assoc]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma bound_mul {a b t : ℝ} (h : a ≤ t ∧ t ≤ b) (c : ℝ) :
    min (a*c) (b*c) ≤ t*c ∧ t*c ≤ max (a*c) (b*c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 hc),
           le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 hc),
           le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 hc)⟩

lemma Brackets.raw (hx : e.Brackets x) (hy : f.Brackets y) :
    (e.raw f).Brackets (x*y) := by
  have h := bound_mul hx y
  have hl := bound_mul hy (e.lo:ℝ)
  have hr := bound_mul hy (e.hi:ℝ)
  simp only [Brackets,I.raw,Int.cast_min,Int.cast_max,Int.cast_mul]
  simp only [mul_comm _ (e.lo:ℝ)] at hl
  simp only [mul_comm _ (e.hi:ℝ)] at hr
  exact ⟨(min_le_min hl.1 hr.1).trans h.1, h.2.trans (max_le_max hl.2 hr.2)⟩

lemma Brackets.quo {n : ℤ} (hx : e.Brackets x) (hn : 0 < n) :
    (e.quo n).Brackets (x/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hdiv (m : ℤ) : ((m/n:ℤ):ℝ) * n ≤ m := by exact_mod_cast Int.ediv_mul_le m hn.ne'
  simp only [Brackets,I.quo,Int.cast_neg,le_div_iff₀ hn',div_le_iff₀ hn']
  refine ⟨(hdiv e.lo).trans hx.1,?_⟩
  have h := hdiv (-e.hi)
  rw [Int.cast_neg] at h
  linarith [hx.2]

lemma Holds.quo {n : ℤ} (hx : e.Holds x) (hn : 0 < n) : (e.quo n).Holds (x/n) := by
  rw [Holds,div_mul_eq_mul_div]
  exact Brackets.quo hx hn

lemma Holds.mul (hx : e.Holds x) (hy : f.Holds y) : (e.mul f).Holds (x*y) := by
  have h := (Brackets.raw hx hy).quo scale_pos
  rw [show x*(scale:ℝ)*(y*scale)/scale = x*y*scale by
    have h' := scale_pos_real
    field_simp] at h
  exact h

lemma Brackets.sum {g : ℕ → I} {u : ℕ → ℝ} (m : ℕ)
    (h : ∀ j < m, (g j).Brackets (u j)) :
    (I.sum g m).Brackets (∑ j ∈ Finset.range m, u j) := by
  induction m with
  | zero => simp [I.sum,Brackets,I.zero,pt]
  | succ m ih =>
    rw [I.sum,Finset.sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h m (by omega))

lemma Holds.sum {g : ℕ → I} {u : ℕ → ℝ} (m : ℕ)
    (h : ∀ j < m, (g j).Holds (u j)) :
    (I.sum g m).Holds (∑ j ∈ Finset.range m, u j) := by
  rw [Holds,Finset.sum_mul]
  exact Brackets.sum m h

lemma convolution_holds {f g : ℕ → I} {u v : ℕ → ℝ} {n : ℕ}
    (hf : ∀ j ≤ n, (f j).Holds (u j)) (hg : ∀ j ≤ n, (g j).Holds (v j)) :
    (convolution f g n).Holds (conv u v n) := by
  have h := (Brackets.sum (g := fun j => (f j).raw (g (n-j)))
    (u := fun j => (u j * scale)*(v (n-j) * scale)) (n+1)
    (fun j hj => Brackets.raw (hf j (by omega)) (hg (n-j) (by omega)))).quo scale_pos
  unfold Holds conv convolution
  convert h using 1
  rw [Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h' := scale_pos_real
  field_simp

lemma Holds.constant (hx : e.Holds x) (n : ℕ) :
    (e.constant n).Holds (constJ x n) := by
  by_cases h : n = 0 <;> simp [I.constant,constJ,h,hx,zero_holds]

lemma Holds.time (hx : e.Holds x) (n : ℕ) : (e.time n).Holds (timeJ x n) := by
  by_cases h : n = 0
  · simp [h,I.time,timeJ,hx]
  by_cases h' : n = 1 <;> simp [I.time,timeJ,h,h',zero_holds,step_holds]

lemma Holds.segment (hx : e.Holds x) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (zero.hull e).Holds (r*x) := by
  simp only [Holds,Brackets,hull,zero,pt,Int.cast_min,Int.cast_max,Int.cast_zero,mul_assoc]
  have a : min 0 (e.lo:ℝ) ≤ x*scale := (min_le_right _ _).trans hx.1
  have b : x*scale ≤ max 0 (e.hi:ℝ) := hx.2.trans (le_max_right _ _)
  constructor
  · exact (by nlinarith [min_le_left (0:ℝ) (e.lo:ℝ),hr.1,hr.2] :
      min 0 (e.lo:ℝ) ≤ r*min 0 (e.lo:ℝ)).trans (mul_le_mul_of_nonneg_left a hr.1)
  · exact (mul_le_mul_of_nonneg_left b hr.1).trans
      (by nlinarith [le_max_left (0:ℝ) (e.hi:ℝ),hr.1,hr.2])

lemma Holds.inner (hx : e.Holds x) (h : e.fits f = true) : f.Inner x := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨lt_of_lt_of_le (Int.cast_lt.mpr h.1) hx.1,lt_of_le_of_lt hx.2 (Int.cast_lt.mpr h.2)⟩

lemma Holds.bound (hx : e.Holds x) (h : e.cap = true) : ‖x‖ < cutoff := by
  simp only [cap,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Real.norm_eq_abs,abs_lt]
  unfold cutoff
  have lo : (-1000000:ℝ)*scale < e.lo := by exact_mod_cast h.1
  have hi : (e.hi:ℝ) < 1000000*scale := by exact_mod_cast h.2
  exact ⟨lt_of_mul_lt_mul_right (lo.trans_le hx.1) scale_pos_real.le,
    lt_of_mul_lt_mul_right (hx.2.trans_lt hi) scale_pos_real.le⟩

end I
end StableHeat.Cert
