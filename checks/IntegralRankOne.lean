import checks.IntegratedDeviation

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

theorem rank_one_integral (M : Model a) (he : 0 < ε) (hs : ε ≤ s) (ht : s ≤ t)
    (hg : Data g) (hc : AtInfinity g) :
    let I₀ := totalDeviation a ε g s t
    ‖(model_flow M he hs ht hg).evolution - projector M.toFrame‖ ≤
      exp (-delta a * log (t/s)) + I₀ * exp I₀ := by
  obtain ⟨hi,hv,hu⟩ := deviation_costs M he hg hc (he.trans_le hs) ht
  let H := model_flow M he hs ht hg
  let G : DominatedFlow M.toFrame s t (rateAt a (pulse a ε) g) (totalDeviation a ε g s t) :=
    ⟨H.toRegime,hv⟩
  rw [H.independent G]
  exact rank_one_perturbation G hi hu

lemma model_deviation_bound (M : Model a) (he : 0 < ε) (hh : ε ≤ h)
    (J : Local a R 1 h f) (K : Local a R 1 l g) (ht : 0 < t) (z : ℝ)
    (hd : ∀ y, potential a t y - base a ε t y ≤ C*(ε/t)^θ a/t) :
    logDefect a ε (fun y => f y+g y) (log t) z ≤
      C*(ε/t)^θ a + M.lateC R*(h/t)^θ a + a*(t/l) := by
  let y := √t*z
  have ha : Input a (pulse a ε) f := ⟨M.ha,(pulse_pos _ he).le,J.hg⟩
  have hx := rate_change ha K ht y
  have hs := M.rate_late he hh data_zero J ht y
  simp only [zero,zero_add,one_rpow,mul_one] at hs
  simp only [one_rpow,mul_one] at hx
  have hy : base a ε t y ≤ Mix.potential a t y := base_le M.ha (pulse_pos a he).le ht y
  change rateAt a (pulse a ε) f t y - rateAt a (pulse a ε) zero t y ≤ _ at hs
  have hz := hd y
  have heq : rateAt a (pulse a ε) zero t y = base a ε t y := by
    rw [rateAt,Y_zero,base]
  have hb : rateAt a (pulse a ε) zero t y ≤ rateAt a (pulse a ε) f t y := by
    have h₀ : Input a (pulse a ε) zero := ⟨M.ha,(pulse_pos _ he).le,data_zero⟩
    simpa only [zero,zero_add] using sub_nonneg.mp (rate_change h₀ J ht y).1
  rw [logDefect,Wg,exp_log ht,show StableHeat.W a z = t * potential a t y by
    rw [Mix.potential,show y/√t = z from mul_div_cancel_left₀ _ (sqrt_pos_of_pos ht).ne',
      mul_div_cancel₀ _ ht.ne'],← mul_sub,abs_mul,abs_of_pos ht]
  have hc := (sub_nonneg.mpr hy).trans hz
  have hu := (sub_nonneg.mpr hb).trans hs
  have hk := hx.1.trans hx.2
  have hh' : a*(t/l) = a/l*t := by ring
  rw [hh']
  have hm : t * |rateAt a (pulse a ε) (fun x => f x+g x) t y - potential a t y| ≤
      t * (C*(ε/t)^θ a/t + M.lateC R*(h/t)^θ a/t + a/l) := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact hm.trans_eq (by field_simp)

end StableHeat.Gap

#print axioms StableHeat.Gap.rank_one_integral
#print axioms StableHeat.Gap.model_deviation_bound
