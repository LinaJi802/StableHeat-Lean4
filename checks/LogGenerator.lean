import checks.LogGauge

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
open Manuscript.Details (generator curve_rule)

theorem log_generator (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hf : Data f) (s z) :
    let t := exp s
    HasDerivAt (fun r => wz a ε f (exp r) z)
      (generator (wz a ε f t) z + (p a - 1/2 - Wg a ε f t z) * wz a ε f t z) s := by
  have hp := pulse_pos a he
  have H : Input a (pulse a ε) f := ⟨ha,hp.le,hf⟩
  have hc := H.B_classical hp
  have hg : wz a ε f (exp s) = gauge a ε (exp s) (B a (pulse a ε) f (exp s)) := rfl
  dsimp only
  rw [hg,gauge_generator (hc.dx _ (exp_pos s)) (hc.dxx _ (exp_pos s)) _ _ _ (exp_pos s)]
  apply ((magnify_log a ε z s).mul (H.log_coordinate hp s z)).congr_deriv
  simp only [variation,gauge,Wg]
  ring

theorem scaled_generator (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hf : Data f) (s z) :
    let t := exp s
    HasDerivAt (fun r => wScaled a ε f (exp r) z)
      ((t/ε)^ρ a (Lambda a) * (generator (wz a ε f t) z +
        (Lambda a - Wg a ε f t z) * wz a ε f t z)) s := by
  have hh := div_pos (exp_pos s) he
  have hr := ((hasDerivAt_exp s).div_const ε).rpow_const (p := ρ a (Lambda a)) (.inl hh.ne')
  have h : HasDerivAt (fun r => (exp r/ε)^ρ a (Lambda a))
      (ρ a (Lambda a)*(exp s/ε)^ρ a (Lambda a)) s := by
    apply hr.congr_deriv
    rw [rpow_sub_one hh.ne']
    field_simp
  apply (h.mul (log_generator ha he hf s z)).congr_deriv
  unfold ρ
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.log_generator
#print axioms StableHeat.Mix.scaled_generator

