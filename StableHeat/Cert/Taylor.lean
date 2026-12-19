import StableHeat.Cert.Flow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Actual Taylor coefficients of a smooth solution, normalized by h^n/n!. -/
noncomputable section
namespace StableHeat.Cert
open Set Real Filter Topology
open scoped ContDiff

def step : ℝ := 1/50

lemma step_pos : 0 < step := by norm_num [step]

def jet (x : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  iteratedDeriv n f x * step^n / n.factorial

def conv (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

def constJ (c : ℝ) (n : ℕ) := if n = 0 then c else 0
def timeJ (x : ℝ) (n : ℕ) := if n = 0 then x else if n = 1 then step else 0

@[simp] lemma jet_zero (x : ℝ) (f : ℝ → ℝ) : jet x f 0 = f x := by simp [jet]

lemma jet_const (x c : ℝ) (n : ℕ) : jet x (fun _ => c) n = constJ c n := by
  by_cases h : n = 0 <;> simp [jet,iteratedDeriv_const,h,constJ]

lemma jet_time (x : ℝ) (n : ℕ) : jet x (fun t => t) n = timeJ x n := by
  by_cases h : n = 0
  · simp [h,timeJ]
  by_cases h' : n = 1 <;> simp [jet,h,h',iteratedDeriv_fun_id,timeJ]

lemma jet_scale (x c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    jet x (fun t => c*f t) n = c*jet x f n := by
  rw [jet,iteratedDeriv_const_mul_field,jet]
  ring

lemma jet_add {x : ℝ} {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    jet x (fun t => f t + g t) n = jet x f n + jet x g n := by
  unfold jet
  rw [iteratedDeriv_fun_add hf hg]
  ring

lemma jet_sub {x : ℝ} {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    jet x (fun t => f t - g t) n = jet x f n - jet x g n := by
  unfold jet
  rw [iteratedDeriv_fun_sub hf hg]
  ring

lemma jet_mul {x : ℝ} {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    jet x (fun t => f t * g t) n = conv (jet x f) (jet x g) n := by
  unfold jet conv
  rw [iteratedDeriv_fun_mul hf hg,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have eq : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hp : step^n = step^i * step^(n-i) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [hp]
  have h₁ := Nat.factorial_pos n
  have h₂ := Nat.factorial_pos i
  have h₃ := Nat.factorial_pos (n-i)
  field_simp
  rw [← eq]
  ring

lemma jet_succ {f g : ℝ → ℝ} {x : ℝ} (h : deriv f =ᶠ[𝓝 x] g) (n : ℕ) :
    jet x f (n+1) = jet x g n / (50*(n+1:ℝ)) := by
  unfold jet
  rw [iteratedDeriv_succ', h.iteratedDeriv_eq, Nat.factorial_succ, pow_succ]
  push_cast
  unfold step
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def rhsJ (a x : ℝ) (z : ℕ → Vec) (n : ℕ) : Vec :=
  ![(a-1)*conv (fun j => z j 1 - timeJ x j) (fun j => z j 0) n,
    constJ (1-2/(a-1)) n + 2*z n 0 +
      conv (fun j => timeJ x j - z j 1) (fun j => z j 1) n,
    z n 3,
    conv (timeJ x) (fun j => z j 3) n +
      2 * conv (fun j => a*z j 0 - constJ 1 j) (fun j => z j 2) n]

namespace Curve
variable {a w : ℝ} (P : Curve a w)
def coeff (x : ℝ) (n : ℕ) : Vec := fun i => jet x (P.atCoord i) n

@[simp] lemma coeff_zero (x : ℝ) : P.coeff x 0 = P.y x := by
  ext i
  simp [coeff,atCoord]

lemma recurrence {x : ℝ} (hx : x ∈ window) (hn : ‖P.y x‖ < cutoff) (n : ℕ) (i : Coord) :
    P.coeff x (n+1) i = rhsJ a x (P.coeff x) n i / (50*(n+1:ℝ)) := by
  have hs (j : Coord) : ContDiffAt ℝ n (P.atCoord j) x :=
    (contDiffOn_infty.mp (P.coordSmooth j) n).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have ht : ContDiffAt ℝ n (fun t : ℝ => t) x := contDiffAt_id
  rw [coeff,jet_succ (P.deriv_eq hx hn i)]
  congr 1
  fin_cases i
  · change jet x (fun t => (a-1)*(P.atCoord 1 t-t)*P.atCoord 0 t) n =
      (a-1)*conv _ _ n
    simp_rw [mul_assoc (a-1) (_ - _) (P.atCoord 0 _)]
    rw [jet_scale,jet_mul ((hs 1).sub ht) (hs 0)]
    have e : jet x (fun t => P.atCoord 1 t - t) =
        fun j => P.coeff x j 1 - timeJ x j := by
      funext j
      rw [jet_sub ((contDiffOn_infty.mp (P.coordSmooth 1) j).contDiffAt
        (isOpen_Ioo.mem_nhds hx)) (show ContDiffAt ℝ j (fun t => t) x from contDiffAt_id), jet_time]
      rfl
    rw [e]
    rfl
  · change jet x (fun t => 1-2/(a-1)+2*P.atCoord 0 t+(t-P.atCoord 1 t)*P.atCoord 1 t) n =
      constJ _ n + 2 * P.coeff x n 0 + conv _ _ n
    rw [jet_add (contDiffAt_const.add (contDiffAt_const.mul (hs 0)))
        ((ht.sub (hs 1)).mul (hs 1)),
      jet_add contDiffAt_const (contDiffAt_const.mul (hs 0)), jet_const, jet_scale,
      jet_mul (ht.sub (hs 1)) (hs 1)]
    have e : jet x (fun t => t-P.atCoord 1 t) =
        fun j => timeJ x j - P.coeff x j 1 := by
      funext j
      rw [jet_sub (show ContDiffAt ℝ j (fun t => t) x from contDiffAt_id) ((contDiffOn_infty.mp (P.coordSmooth 1) j).contDiffAt
        (isOpen_Ioo.mem_nhds hx)), jet_time]
      rfl
    rw [e]
    rfl
  · rfl
  · change jet x (fun t => t*P.atCoord 3 t + 2*(a*P.atCoord 0 t-1)*P.atCoord 2 t) n =
      conv _ _ n + 2*conv _ _ n
    simp_rw [mul_assoc (2:ℝ) (_ - _) (P.atCoord 2 _)]
    rw [jet_add (ht.mul (hs 3))
      (contDiffAt_const.mul (((contDiffAt_const.mul (hs 0)).sub contDiffAt_const).mul (hs 2))),
      jet_mul ht (hs 3),jet_scale,
      jet_mul ((contDiffAt_const.mul (hs 0)).sub contDiffAt_const) (hs 2)]
    have e : jet x (fun t => a*P.atCoord 0 t-1) =
        fun j => a*P.coeff x j 0 - constJ 1 j := by
      funext j
      rw [jet_sub (contDiffAt_const.mul ((contDiffOn_infty.mp (P.coordSmooth 0) j).contDiffAt
        (isOpen_Ioo.mem_nhds hx))) contDiffAt_const, jet_scale, jet_const]
      rfl
    rw [e, show jet x (fun t => t) = timeJ x from funext (jet_time x)]
    rfl

lemma taylor {x : ℝ} (hx : Icc x (x+step) ⊆ window) (n : ℕ) (i : Coord) :
    ∃ z ∈ Icc x (x+step), P.y (x+step) i =
      (∑ j ∈ Finset.range (n+1), P.coeff x j i) + P.coeff z (n+1) i := by
  have hp := lt_add_of_pos_right x step_pos
  have hu : uIcc x (x+step) ⊆ window := by rwa [uIcc_of_le hp.le]
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hp.ne
    ((contDiffOn_infty.mp (P.coordSmooth i) (n+1)).mono hu)
  rw [uIoo_of_lt hp] at hz
  refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
  rw [taylor_within_apply, add_sub_cancel_left] at he
  have eq : taylorWithinEval (P.atCoord i) n (uIcc x (x+step)) x (x+step) =
      ∑ j ∈ Finset.range (n+1), P.coeff x j i := by
    rw [taylor_within_apply,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hp.ne)
      ((contDiffOn_infty.mp (P.coordSmooth i) j).contDiffAt
        (isOpen_Ioo.mem_nhds (hu left_mem_uIcc))) left_mem_uIcc]
    unfold coeff jet
    rw [smul_eq_mul]
    ring
  rw [taylor_within_apply, add_sub_cancel_left] at eq
  rw [eq] at he
  exact (sub_eq_iff_eq_add'.mp he)

end Curve
end StableHeat.Cert
