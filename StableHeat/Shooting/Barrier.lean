import StableHeat.Shooting.Field
import StableHeat.Sturm

/-!
# Riccati barriers on finite and infinite time intervals

Write u' = 2q + (x-c)c where c is the projection of u onto [0,x+K].
A nonincreasing q together with u(0)=u(T)=0 forces u ≥ 0. The upper
barrier and the small slope bound at infinity remove the projection.
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Topology Real

/-- Elementary one-sided barrier, allowing tangency. -/
lemma no_negative {f d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ x ≥ 0, HasDerivAt f (d x) x) (h0 : 0 ≤ f 0)
    (h' : ∀ x ∈ Icc 0 T, f x < 0 → 0 ≤ d x) : 0 ≤ f T := by
  by_contra! hn
  let e := -f T / (T+1)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  let g := fun x => f x + e*x
  have dg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (d x + e*1) x :=
    (h x hx).add ((hasDerivAt_id' x).const_mul e)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    (f := g) (fun t ht => (dg t ht.1).continuousAt.continuousWithinAt)
  have hT' : g T < 0 := by
    have eq : e*(T+1) = -f T := div_mul_cancel₀ _ (by linarith)
    unfold g
    linarith
  have hneg : g x < 0 := (hm (right_mem_Icc.mpr hT)).trans_lt hT'
  have hx' : 0 < x := hx.1.lt_of_ne (by rintro rfl; unfold g at hneg; linarith)
  have hf : f x < 0 := by unfold g at hneg; nlinarith [hx.1]
  have hd := min_deriv_nonpos hx' hx.2 (fun _ hy => hm hy)
    (dg x hx.1).hasDerivWithinAt
  linarith [h' x hx hf]

/-- The slope barrier once the true Riccati equation holds. -/
lemma small_slope {u q : ℝ → ℝ} {c M T x : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : 0 ≤ x) (hT : x ≤ T)
    (hlarge : 2*M+c < c*(1-c)*x^2) (hterm : u T ≤ c*T)
    (hd : ∀ t ∈ Icc x T, HasDerivAt u (2*q t + (t-u t)*u t) t)
    (hq : ∀ t ∈ Icc x T, -M ≤ q t) :
    u x ≤ c*x := by
  by_contra! hn
  have h : x < T := hT.lt_of_ne (by rintro rfl; linarith)
  let f := fun t => u t - c*t
  have df (t) (ht : t ∈ Icc x T) : HasDerivAt f (2*q t+(t-u t)*u t-c*1) t :=
    (hd t ht).sub ((hasDerivAt_id' t).const_mul c)
  obtain ⟨z,hz,he,hp⟩ := first_cross h (f := f)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (sub_pos.mpr hn) (sub_nonpos.mpr hterm)
  have e := min_deriv_nonpos hz.1 le_rfl (f := f) (by
    intro t ht
    rcases ht.2.eq_or_lt with eq | lt
    · exact le_of_eq (congrArg f eq.symm)
    exact he.le.trans (hp t ⟨ht.1,lt⟩).le) (df z ⟨hz.1.le,hz.2⟩).hasDerivWithinAt
  have hm := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx (hx.trans hz.1.le)).mpr hz.1.le)
    (mul_nonneg hc.le (sub_nonneg.mpr hc'.le))
  rw [show u z = c*z from sub_eq_zero.mp he] at e
  linarith [hq z ⟨hz.1.le,hz.2⟩]

structure Riccati (u q : ℝ → ℝ) (K : ℝ) : Prop where
  k0 : 0 ≤ K
  init : u 0 = 0
  ode : ∀ t ≥ 0, HasDerivAt u
    (2*q t + (t-clip (t+K) (u t))*clip (t+K) (u t)) t

namespace Riccati
variable {u q : ℝ → ℝ} {K : ℝ} (r : Riccati u q K)
include r

lemma nonneg (h : ∀ t ≥ 0, 0 ≤ q t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  apply no_negative ht r.ode r.init.ge
  intro x hx hn
  rw [clip_zero hn.le]
  linarith [h x hx.1]

lemma nonpos (h : ∀ t ≥ 0, q t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : u t ≤ 0 := by
  have hd (x : ℝ) (hx : 0 ≤ x) := ((weight_deriv x).mul (r.ode x hx)).neg
  have e : 0 ≤ -(weight t * u t) := by
    apply no_negative ht hd (by simp [r.init])
    intro x hx hn
    have hp := pos_of_mul_pos_right (neg_neg_iff_pos.mp hn) (weight_pos _).le
    have hl : clip (x+K) (u x) ≤ u x := max_le hp.le (min_le_right _ _)
    have ma := mul_le_mul_of_nonneg_left hl hx.1
    have e : 2*q x + (x-clip (x+K) (u x))*clip (x+K) (u x) ≤ x*u x := by
      nlinarith [h x hx.1,sq_nonneg (clip (x+K) (u x))]
    linarith [mul_le_mul_of_nonneg_left e (weight_pos x).le]
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp e) (weight_pos _)

lemma upper (h : ∀ t ≥ 0, 2*q t ≤ 1 + K^2) {t : ℝ} (ht : 0 ≤ t) : u t ≤ t+K := by
  have hd (x : ℝ) (hx : 0 ≤ x) := ((hasDerivAt_id' x).add_const K).sub (r.ode x hx)
  apply sub_nonneg.mp
  apply no_negative ht hd (by simp [r.init,r.k0])
  intro x hx hn
  rw [clip_top (add_nonneg hx.1 r.k0) (sub_neg.mp hn).le]
  nlinarith [h x hx.1, mul_nonneg hx.1 r.k0]

lemma terminal {T : ℝ} (hq : AntitoneOn q (Ici 0)) (he : u T = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ u t := by
  by_contra! hn
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1)
    (f := u) (fun y hy => (r.ode y hy.1).continuousAt.continuousWithinAt)
  have neg : u x < 0 := (hm (right_mem_Icc.mpr ht.1)).trans_lt hn
  have pos : 0 < x := hx.1.lt_of_ne (by rintro rfl; linarith [r.init])
  have e := min_deriv_nonpos pos hx.2 (fun _ hy => hm hy)
    (r.ode x hx.1).hasDerivWithinAt
  rw [clip_zero neg.le] at e
  have hxT : x < T := (hx.2.trans ht.2).lt_of_ne (by rintro rfl; linarith)
  obtain ⟨z,hz,hz',hp⟩ := first_cross (f := fun t => -u t) hxT
    (fun y hy => (r.ode y (hx.1.trans hy.1)).neg.continuousAt.continuousWithinAt)
    (neg_pos.mpr neg) (by simp [he])
  have hinc : -u x ≤ -u z := by
    apply inc_of_hasDeriv (f := fun t => -u t) hz.1.le
      (fun y hy => (r.ode y (hx.1.trans hy.1)).neg.continuousAt.continuousWithinAt)
    intro y hy
    refine ⟨_,(r.ode y (hx.1.trans hy.1.le)).neg,?_⟩
    have hy' := neg_pos.mp (hp y ⟨hy.1.le,hy.2⟩)
    rw [clip_zero hy'.le]
    have le : q y ≤ q x := hq hx.1 (hx.1.trans hy.1.le) hy.1.le
    linarith
  linarith

lemma actual {t : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ u t) (hh : u t ≤ t+K) :
    HasDerivAt u (2*q t+(t-u t)*u t) t := by
  simpa only [clip_eq hl hh] using r.ode t ht

end Riccati
end StableHeat.Shooting
