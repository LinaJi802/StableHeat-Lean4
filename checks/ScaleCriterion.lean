import checks.ScaleDifference

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}

omit m in
lemma square_identity {w : Ω}
    (ho : (Y D.S w : Measure ℝ) ≤ X D.S w) (hp : 0 < capital X Y D.S w)
    (hf : normalizedPositive X Y (sqMark D.ξ) D.S w < ∞) :
    (∫⁻ y, ENNReal.ofReal (y^2) ∂((D.state (X D.S w) : Measure ℝ) - (D.state (Y D.S w) : Measure ℝ))) =
      ENNReal.ofReal (D.weight * (D.h⁻¹ * (moment2 X Y D.ξ D.S w * capital X Y D.S w))) := by
  rw [D.square ho,ENNReal.ofReal_mul D.weight_pos.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr D.hh.le),
    ENNReal.ofReal_mul (show 0 ≤ moment2 X Y D.ξ D.S w from ENNReal.toReal_nonneg),
    moment2,ENNReal.ofReal_toReal hf.ne,normalizedPositive,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

omit m in
lemma admissible {w : Ω}
    (ho : (Y D.S w : Measure ℝ) ≤ X D.S w) (hp : 0 < capital X Y D.S w)
    (hf : normalizedPositive X Y (sqMark D.ξ) D.S w < ∞)
    (hs : capital X Y D.S w ≤ d*D.h^(p a))
    (hy : D.weight * eval (Y D.S w) (Growth.window (1/32) D.h D.ξ) ≤ R)
    (hr : D.h⁻¹ * moment2 X Y D.ξ D.S w ≤ R) :
    Admissible d R (D.state (X D.S w)) (D.state (Y D.S w)) := by
  have he : mass (D.state (X D.S w)) - mass (D.state (Y D.S w)) =
      D.weight * capital X Y D.S w := by rw [D.state_mass,D.state_mass,←mul_sub,capital]
  refine ⟨he.symm ▸ mul_pos D.weight_pos hp,?_,(D.background _).trans_le hy,?_⟩
  · rw [he,D.weight_eq,one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (rpow_pos_of_pos D.hh _)).mpr hs
  have hm : Measurable (fun y : ℝ => y^2) := by fun_prop
  have nn (y : ℝ) : 0 ≤ y^2 := sq_nonneg y
  rw [second,he]
  constructor
  · rw [←lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ nn),
      D.square_identity ho hp hf]
    exact ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) hm.aestronglyMeasurable,
    D.square_identity ho hp hf,ENNReal.toReal_ofReal (mul_nonneg D.weight_pos.le
      (mul_nonneg (inv_nonneg.mpr D.hh.le) (mul_nonneg
        (show 0 ≤ moment2 X Y D.ξ D.S w from ENNReal.toReal_nonneg) hp.le)))]
  rw [← mul_assoc D.h⁻¹,mul_left_comm D.weight]
  exact mul_le_mul_of_nonneg_right hr (mul_pos D.weight_pos hp).le

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.square_identity
#print axioms StableHeat.Restart.Zoom.admissible

