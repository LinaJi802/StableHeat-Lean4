import StableHeat.Dynkin.Slice

/-! Predictable rate for the exponential of two simultaneous tests.
Only the single mark in the common Poisson measure appears here. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat

def root (a x : ℝ) := x^(1/a)
def amp (a : ℝ) (φ ψ f g : ℝ → ℝ) (x : ℝ) :=
  φ x * root a (f x) + ψ x * root a (g x)
def energy (a : ℝ) (φ ψ f g : ℝ → ℝ) :=
  ∫ x, (amp a φ ψ f g x)^a
def rate (a : ℝ) (φ ψ d e f g : ℝ → ℝ) :=
  energy a φ ψ f g - (pair f d + pair g e)

structure Bounded (B : ℝ) (φ : ℝ → ℝ) : Prop where
  meas : Measurable φ
  norm : ∀ y, |φ y| ≤ B

structure Plus (B : ℝ) (φ : ℝ → ℝ) : Prop extends Bounded B φ where
  nn : ∀ y, 0 ≤ φ y

variable {a B C y z : ℝ} {φ ψ d e f g : ℝ → ℝ}
lemma Bounded.bb (h : Bounded B φ) : BB φ := ⟨h.meas,_,h.norm⟩
lemma Bounded.nonneg (h : Bounded B φ) : 0 ≤ B := (abs_nonneg _).trans (h.norm 0)
lemma Bounded.mono (h : Bounded B φ) (hb : B ≤ C) : Bounded C φ :=
  ⟨h.meas,fun y => (h.norm y).trans hb⟩
lemma Plus.mono (h : Plus B φ) (hb : B ≤ C) : Plus C φ :=
  ⟨h.toBounded.mono hb,h.nn⟩
lemma Plus.le (h : Plus B φ) (y) : φ y ≤ B := (le_abs_self _).trans (h.norm y)
lemma root_nonneg (a) (h : 0 ≤ y) : 0 ≤ root a y := rpow_nonneg h _
lemma root_pow (ha : 0 < a) (h : 0 ≤ y) : (root a y)^a = y := by
  rw [root,← rpow_mul h,one_div,inv_mul_cancel₀ ha.ne',rpow_one]

lemma amp_nn (a) (hφ : Plus B φ) (hψ : Plus C ψ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (x) : 0 ≤ amp a φ ψ f g x :=
  add_nonneg (mul_nonneg (hφ.nn _) (root_nonneg _ (hf _)))
    (mul_nonneg (hψ.nn _) (root_nonneg _ (hg _)))

lemma pow_add (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (y+z)^a ≤ (2:ℝ)^a*(y^a+z^a) := by
  have hu : y+z ≤ 2*max y z := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hl := hy.trans (le_max_left y z)
  refine (rpow_le_rpow (add_nonneg hy hz) hu ha).trans ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total y z with he|he
  · rw [max_eq_right he]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left he]; exact le_add_of_nonneg_right (by positivity)

def factor (a B : ℝ) := (2:ℝ)^a*B^a

lemma amp_bound (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x) :
    |amp a φ ψ f g x ^ a| ≤ factor a B * (f x+g x) := by
  have h₁ := root_nonneg a (hf x)
  have h₂ := root_nonneg a (hg x)
  rw [abs_of_nonneg (rpow_nonneg (amp_nn a hφ hψ hf hg x) _)]
  refine (rpow_le_rpow (amp_nn a hφ hψ hf hg x) (add_le_add
    (mul_le_mul_of_nonneg_right (hφ.le x) h₁)
    (mul_le_mul_of_nonneg_right (hψ.le x) h₂)) ha.le).trans ?_
  rw [← mul_add,mul_rpow hφ.nonneg (add_nonneg h₁ h₂)]
  have hh := pow_add ha.le h₁ h₂
  rw [root_pow ha (hf x),root_pow ha (hg x)] at hh
  refine (mul_le_mul_of_nonneg_left hh (rpow_nonneg hφ.nonneg _)).trans_eq ?_
  unfold factor; ring

lemma energy_bound (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ) (hf : Slice f) (hg : Slice g) :
    |energy a φ ψ f g| ≤ factor a B * (total f + total g) := by
  have hi := (hf.int.add hg.int).const_mul (factor a B)
  have hm : Measurable (fun y => amp a φ ψ f g y ^ a) :=
    ((hφ.meas.mul (hf.meas.pow_const _)).add (hψ.meas.mul (hg.meas.pow_const _))).pow_const _
  have hb (y) : |amp a φ ψ f g y ^ a| ≤ factor a B * (f+g) y :=
    amp_bound ha hφ hψ hf.nn hg.nn y
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact hb y)
  refine abs_integral_le_integral_abs.trans ((integral_mono hj.abs hi hb).trans_eq ?_)
  rw [integral_const_mul,integral_add' hf.int hg.int]; rfl

lemma rate_bound (ha : 0 < a) (hφ : Plus B φ) (hψ : Plus B ψ) (hd : Bounded B d)
    (he : Bounded B e) (hf : Slice f) (hg : Slice g) :
    |rate a φ ψ d e f g| ≤ (factor a B + B) * (total f + total g) := by
  refine (abs_sub _ _).trans ((add_le_add (energy_bound ha hφ hψ hf hg)
    ((abs_add_le _ _).trans (add_le_add (hf.bound hd.bb hd.norm)
      (hg.bound he.bb he.norm)))).trans_eq ?_)
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {u v : Ω → ℝ → ℝ}

lemma pair_meas (hu : Measurable (Function.uncurry u)) (hd : Measurable d) :
    Measurable (fun w => pair (u w) d) :=
  (hu.mul (hd.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma energy_meas (a) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (fun w => energy a φ ψ (u w) (v w)) := by
  have hm : Measurable (fun p : Ω × ℝ => amp a φ ψ (u p.1) (v p.1) p.2 ^ a) :=
    (((hφ.comp measurable_snd).mul (hu.pow_const _)).add
      ((hψ.comp measurable_snd).mul (hv.pow_const _))).pow_const _
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma rate_meas (a) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hd : Measurable d) (he : Measurable e) :
    Measurable (fun w => rate a φ ψ d e (u w) (v w)) :=
  (energy_meas a hu hv hφ hψ).sub ((pair_meas hu hd).add (pair_meas hv he))

end StableHeat.SPDE.Dynkin
