import checks.Average

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Fubini estimate used just before (4.17). The cost is supported
on the stopped interval, and the kernel is integrated over all
translations before restricting the averaging window. -/

def translated (s t : ℝ) (f g : ℝ → ℝ) (u : ℝ) :=
  ∫ v in Ioc s t, f v * g (u-v)

lemma translated_int (hf : IntegrableOn f (Ioc s t)) (hg : Integrable g)
    (hm : Measurable g) :
    Integrable (fun q : ℝ × ℝ => f q.1 * g (q.2-q.1))
      ((volume.restrict (Ioc s t)).prod volume) := by
  have he : Measurable (fun q : ℝ × ℝ => g (q.2-q.1)) := hm.comp (measurable_snd.sub measurable_fst)
  have h₁ : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1)
      ((volume.restrict (Ioc s t)).prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  refine (integrable_prod_iff (h₁.mul he.aestronglyMeasurable)).mpr
    ⟨ae_of_all _ fun v => (hg.comp_sub_right v).const_mul (f v),?_⟩
  refine (hf.norm.mul_const (∫ u, ‖g u‖)).congr (ae_of_all _ fun v => ?_)
  change ‖f v‖ * (∫ u, ‖g u‖) = ∫ u, ‖f v * g (u-v)‖
  simp_rw [norm_mul]
  rw [integral_const_mul,integral_sub_right_eq_self (fun u => ‖g u‖)]

theorem translated_total (hf : IntegrableOn f (Ioc s t)) (hg : Integrable g)
    (hm : Measurable g) :
    Integrable (translated s t f g) ∧ (∫ u, translated s t f g u) =
      (∫ v in Ioc s t, f v) * ∫ u, g u := by
  have hi := translated_int hf hg hm
  refine ⟨hi.integral_prod_right,?_⟩
  unfold translated
  rw [← integral_integral_swap
    (f := fun v u => f v * g (u-v)) hi,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  dsimp only
  rw [integral_const_mul,integral_sub_right_eq_self]

lemma translated_nn (hf : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ f v)
    (hg : ∀ v, 0 ≤ g v) (u) : 0 ≤ translated s t f g u :=
  integral_nonneg_of_ae (hf.mono fun _ h => mul_nonneg h (hg _))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.translated_int
#print axioms StableHeat.Growth.Sampling.translated_total
#print axioms StableHeat.Growth.Sampling.translated_nn

