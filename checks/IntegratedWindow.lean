import checks.MiddleIntegral

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}
variable (I : Window h l)

lemma middle_exact (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hh : 0 < h) (l)
    (hs : 0 < s) (ht : s ≤ t) :
    (∫ r in s..t, middleDensity a ε h l r) =
      middlePrimitive a ε h l t - middlePrimitive a ε h l s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun _ hr => (middle_derivative ha he hh l (hs.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun _ hr => middle_derivative ha he hh l (hs.trans hr.1))
    (middle_integrable ha ε h l hs ht)

theorem Window.middle_bound (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hh : ε ≤ h) :
    (∫ r in I.s..I.t, middleDensity a ε h l r) ≤
      (2/θ a+1)*I.scaleError a := by
  obtain ⟨h₁,h₂,_,_,h₅⟩ := I.price_bounds ha he hh
  rw [middle_exact ha he I.hh l I.spos I.st,middlePrimitive,middlePrimitive]
  have hd := (theta_range ha).1.le
  have h₄ := I.tpos
  have hx := I.hh
  have hz : 0 ≤ (ε/I.t)^θ a/θ a := by positivity
  have hy : 0 ≤ (h/I.t)^θ a/θ a := by positivity
  have hs := div_pos I.spos I.hl
  have hb := div_le_div_of_nonneg_right h₁ hd
  have hc := div_le_div_of_nonneg_right h₂ hd
  simp only [neg_div,add_mul,one_mul,div_mul_eq_mul_div] at *
  rw [mul_div_assoc]
  linarith only [hz,hy,hs,hb,hc,h₅]

end StableHeat.Mix

#print axioms StableHeat.Mix.middle_exact
#print axioms StableHeat.Mix.Window.middle_bound

