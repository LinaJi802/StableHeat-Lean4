import StableHeat.Wake.Halo

/-! Interpolation between absorption and free propagation gives an arbitrarily small exponential cost. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


def pad (a : ℝ) := max 2 ((a-1)^(-p a))

lemma pad_pos (a) : 0 < pad a := lt_max_of_lt_left (by norm_num)
lemma rho_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < ρ a (Lambda a) := by
  have h := (Lambda_bounds ha).1
  unfold γ at h; unfold ρ; linarith
lemma rho_lt (ha : a ∈ Ioo (1:ℝ) 2) : ρ a (Lambda a) < 1 := by
  unfold ρ; linarith [(Lambda_bounds ha).2]

structure Radius (a R : ℝ) : Prop where
  size : width+2 ≤ R
  rate : 1000*((width+2)/R) ≤ ρ a (Lambda a)/2

lemma radius (ha : a ∈ Ioo (1:ℝ) 2) : ∃ R, Radius a R := by
  have hp := rho_pos ha
  have hu := width_pos
  let R := max (width+2) (2000*(width+2)/ρ a (Lambda a))
  have hR : 0 < R := lt_max_of_lt_left (by positivity)
  refine ⟨R,le_max_left _ _,?_⟩
  have hh := (div_le_iff₀ hp).mp (show 2000*(width+2)/ρ a (Lambda a) ≤ R from le_max_right _ _)
  rw [← mul_div_assoc,div_le_iff₀ hR]
  linarith

lemma Radius.two (U : Radius a R) : 2 ≤ R :=
  (le_add_of_nonneg_left width_pos.le).trans U.size
lemma Radius.pos (U : Radius a R) : 0 < R := lt_of_lt_of_le (by norm_num) U.two

lemma blend (hb : b ∈ Icc (0:ℝ) 1) (hd : 0 ≤ D) (hc : x ≤ D)
    (he : x ≤ D*exp (w-y)) : x ≤ D * exp (b*w-b*y) := by
  rcases le_total y w with hy|hy
  · exact hc.trans (le_mul_of_one_le_right hd
      (one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy hb.1))))
  · apply he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hd)
    linarith only [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hy)]

lemma Pilot.soften (U : Pilot a C n) (hr : Radius a R) (hh : 0 < h) (x) :
    expansion a n h (2*h) x ≤
      pad a * exp (ρ a (Lambda a)/2 * tick n) * h^(-p a)*halo (R*h) x := by
  have hp := hr.pos
  have ho := width_pos
  have hf := terminal_data U.ha n hh 0
  have hw := mul_pos ho hh
  have hv := rpow_pos_of_pos hh (-p a)
  have hi := pad_pos a
  have hh' : (width+2)/R ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hr.size⟩
  let d := (width+2)*h
  have hd : 0 < d := by unfold d; positivity
  rw [expansion,delay,show 2*h-h=h by ring]
  have h₁ := via_halo U.ha hf hw (mul_nonneg (by norm_num) (demand_pos a n hh).le)
    (U.initial hh) hh.le x
  have h₂ : functionV a (terminal a n h 0) h x ≤ pad a*h^(-p a) :=
    (hf.universal U.ha hh x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.le)
  have h₃ : functionV a (terminal a n h 0) h x ≤ pad a*h^(-p a) * exp (1000*tick n-x^2/d) := by
    have he : 2 ≤ pad a := le_max_left _ _
    rw [sub_eq_add_neg,exp_add]
    rw [demand,show width*h+2*h=d by unfold d; ring,halo] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right he
      (show 0 ≤ exp (1000*tick n)*h^(-p a)*exp (-(x^2/d)) by positivity)]
  have hu := blend hh' (mul_nonneg hi.le hv.le) h₂ h₃
  rw [show (width+2)/R*(x^2/d) = x^2/(R*h) by unfold d; field_simp,sub_eq_add_neg,exp_add] at hu
  rw [halo]
  refine hu.trans ?_
  rw [← mul_assoc,mul_right_comm (pad a) (h^(-p a))]
  have hm := mul_le_mul_of_nonneg_right hr.rate U.tickPositive.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hm])) hi.le)
      hv.le) (exp_pos _).le

end StableHeat.Growth
