import StableHeat.Regularity.ProfileComparison

noncomputable section
namespace StableHeat.Rigidity
open Set Real MeasureTheory Filter Topology Heat
variable {a x y t s A B C d b : ℝ} {f g h w u v : ℝ → ℝ}

def drift (f g : ℝ → ℝ) (x : ℝ) := 4 * (wr f g x * relative f g x)
def gain (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  4 * ((2 * exp (x^2/2) * f x * g x) *
    ((f x^(a-1)-g x^(a-1)) * relative f g x) + 2 * wr f g x ^ 2 / weightPair f g x)

lemma drift_derivative (hf : Solves a f) (hg : Solves a g) (x) :
    HasDerivAt (drift f g) (gain a f g x) x := by
  apply (((wr_derivative hf hg x).mul (relative_derivative hf hg x)).const_mul 4).congr_deriv
  unfold gain
  ring

lemma relative_sq (hf : Solves a f) (hg : Solves a g) (x) :
    HasDerivAt (fun t => relative f g t ^ 2) (drift f g x / weightPair f g x) x := by
  apply ((relative_derivative hf hg x).pow 2).congr_deriv
  unfold drift
  norm_num
  ring

lemma gain_pos (ha : 1 < a) (hf : Solves a f) (hg : Solves a g) (he : f x ≠ g x) :
    0 < gain a f g x := by
  have h := order_product_pos ha (hf.pos x) (hg.pos x) he
  have h₁ := hf.pos x
  have h₂ := hg.pos x
  have h₃ := weight_pos hf hg x
  unfold gain relative
  positivity

lemma drift_increasing (ha : 1 < a) (hf : Solves a f) (hg : Solves a g) :
    Monotone (drift f g) := by
  apply monotone_of_deriv_nonneg (fun x => (drift_derivative hf hg x).differentiableAt)
  intro x
  rw [(drift_derivative hf hg x).deriv]
  have h := order_product_nn ha (hf.pos x) (hg.pos x)
  have h₁ := hf.pos x
  have h₂ := hg.pos x
  have h₃ := weight_pos hf hg x
  unfold gain relative
  positivity

lemma drift_control (hu : ∀ x, HasDerivAt u (h x / w x) x)
    (hb : ∀ x, u x ∈ Icc (0:ℝ) 1) (hw : ∀ x, w x ∈ Ioc (0:ℝ) C)
    (hm : Monotone h) (hxy : x < y) :
    h x * (y-x) ≤ C ∧ -h y * (y-x) ≤ C := by
  have hc := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope u (fun t => h t / w t) hxy
    hc.continuousOn (fun t _ => hu t)
  have hd := sub_pos.mpr hxy
  rw [div_eq_div_iff (hw t).1.ne' hd.ne'] at he
  have hp : u y-u x ≤ 1 := by linarith only [(hb y).2,(hb x).1]
  have hq : -(u y-u x) ≤ 1 := by linarith only [(hb x).2,(hb y).1]
  constructor
  · refine (mul_le_mul_of_nonneg_right (hm ht.1.le) hd.le).trans ?_
    rw [he]
    exact (mul_le_of_le_one_left (hw t).1.le hp).trans (hw t).2
  refine (mul_le_mul_of_nonneg_right (neg_le_neg (hm ht.2.le)) hd.le).trans ?_
  rw [neg_mul,he,← neg_mul]
  exact (mul_le_of_le_one_left (hw t).1.le hq).trans (hw t).2

lemma only_zero_drift (hu : ∀ x, HasDerivAt u (h x / w x) x)
    (hb : ∀ x, u x ∈ Icc (0:ℝ) 1) (hw : ∀ x, w x ∈ Ioc (0:ℝ) C)
    (hm : Monotone h) (x : ℝ) : h x = 0 := by
  have hc := (hw x).1.trans_le (hw x).2
  have hh (r : ℝ) (hr : 0 < r) : h x * r ≤ C ∧ -h x * r ≤ C := by
    have hi := (drift_control hu hb hw hm (show x < x+r by linarith)).1
    have hj := (drift_control hu hb hw hm (show x-r < x by linarith)).2
    simpa only [add_sub_cancel_left,sub_sub_cancel] using And.intro hi hj
  have hn (k : ℝ) (he : ∀ r > 0, k*r ≤ C) : k ≤ 0 := by
    by_contra! hk
    have := he (C/k+1) (by positivity)
    rw [mul_add,mul_div_cancel₀ _ hk.ne',mul_one] at this
    linarith
  exact le_antisymm (hn _ fun r hr => (hh r hr).1)
    (neg_nonpos.mp (hn _ fun r hr => (hh r hr).2))

theorem positive_unique (ha : 1 < a) (hf : Solves a f) (hg : Solves a g)
    (hA : gaussianBound f A) (hB : gaussianBound g B) : f = g := by
  have hr (x : ℝ) : relative f g x ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,relative_bound hf hg x⟩
  have hw (x : ℝ) : weightPair f g x ∈ Ioc (0:ℝ) ((A+B)^2) :=
    ⟨weight_pos hf hg x,weight_bound hf hg hA hB x⟩
  have hd : drift f g = fun _ => 0 :=
    funext (only_zero_drift (relative_sq hf hg) hr hw (drift_increasing ha hf hg))
  ext x
  by_contra he
  have h := drift_derivative hf hg x
  rw [hd] at h
  exact (gain_pos ha hf hg he).ne' (h.unique (hasDerivAt_const x (0:ℝ)))

end StableHeat.Rigidity
