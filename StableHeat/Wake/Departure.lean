import StableHeat.Wake.Delay

/-! The delayed excess solves a subsolution inequality for the exact self-similar potential. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


def expansion (a n h : ℝ) := delay h (functionV a (terminal a n h 0))
def departure (a n h : ℝ) : SpaceTime := fun t y =>
  expansion a n h t y - infiniteTest a t 0 y

lemma expand_step (ha : a ∈ Ioo (1:ℝ) 2) (n) (hh : 0 < h) (hs : h ≤ s)
    (ht : s ≤ t) :
    expansion a n h t = functionV a (expansion a n h s) (t-s) := by
  rw [expansion,delay,delay,function_flow₀ ha (terminal_data ha _ hh _)
    (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),sub_add_sub_cancel]

lemma depart_nn (ha : a ∈ Ioo (1:ℝ) 2) (n) (hh : 0 < h) (ht : h ≤ t) (x) :
    0 ≤ departure a n h t x := by
  have he := back_order ha n 0 (T := t) (t := t-h) (s := 0) (by linarith) (by linarith) x
  simpa only [departure,expansion,delay,sub_nonneg,backTest,cone,sub_zero,sub_sub_cancel] using he

lemma potential_eq (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (x) :
    potential a t x = a * infiniteTest a t 0 x ^ (a-1) := by
  rw [potential,StableHeat.W,infiniteTest,sub_zero,factor_power ha.1 ht
    ((spectral.1 a ha).positive _).le,mul_div_assoc]

lemma depart_sub (ha : a ∈ Ioo (1:ℝ) 2) (n) (hh : 0 < h) (hs : h < s)
    (ht : s ≤ t) : Mix.Sub s t (potential a) (departure a n h) := by
  have hd := terminal_data ha n hh 0
  have hu := delay_segment ((hd.mild ha).trajectory ha (Free.of_function hd.toBB hd.nn)) hs ht
  have hv : Trajectory (fun r => infiniteTest a r 0)
      (reaction a (fun r => infiniteTest a r 0)) := by
    have he : (fun r => infiniteTest a r 0) = Geometric.V a := by
      funext r y; simp [infiniteTest,Geometric.V,Geometric.shape]
    rw [he]
    exact Geometric.V_trajectory ha
  refine ⟨_,hu.sub (segment hv (hh.trans hs) ht),?_⟩
  intro r hr y
  have hp := hs.trans_le hr.1
  rw [potential_eq ha (hh.trans hp)]
  have hf := (infinite_data ha (hh.trans hp) 0).nn y
  have hg := sub_nonneg.mp (depart_nn ha n hh hp.le y)
  change -(expansion a n h r y ^ a) - -(infiniteTest a r 0 y ^ a) ≤
    -(a*infiniteTest a r 0 y^(a-1)*(expansion a n h r y-infiniteTest a r 0 y))
  linarith only [slope_convex ha.1 hf hg]

lemma depart_prop (M : Model a) (n) (hh : 0 < h) (hs : h < s) (ht : s ≤ t)
    (hc : 0 ≤ C) (he : ∀ y, expansion a n h s y ≤ C * wide (Lambda a) s y) (x) :
    departure a n h t x ≤ M.pay*C*wide (Lambda a) t x := by
  have hp := hh.trans hs
  refine M.propagate hp le_rfl ht (M.rate hp t) (fun r hr =>
    base_le M.ha (pulse_pos a hp).le (hp.trans_le hr.1)) (depart_sub M.ha n hh hs ht)
    hc (fun y => ?_) x
  exact (sub_le_self _ ((infinite_data M.ha hp _).nn y)).trans (he _)

end StableHeat.Growth
