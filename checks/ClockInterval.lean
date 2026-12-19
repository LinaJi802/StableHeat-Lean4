import checks.GapLogIsometry

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h : ℝ} {f g : ℝ → ℝ}

lemma age_interval (hh : 0 < h) (ht : 0 ≤ t) (u v : ℝ) :
    age h t '' Ioc u v = Ioc (age h t u) (age h t v) := by
  have hm := age_monotone hh ht
  rcases le_total u v with he|he
  · exact ContinuousOn.image_Ioc_of_strictMonoOn he (fun s _ =>
      (age_deriv h t s).continuousAt.continuousWithinAt) (hm.strictMonoOn _)
  rw [Ioc_eq_empty_of_le he,Ioc_eq_empty_of_le (hm.monotone he),image_empty]

lemma age_ae (hh : 0 < h) (ht : 0 ≤ t) {p : ℝ → Prop}
    (ha : ∀ᵐ s ∂volume.restrict (Ioc u v), p (age h t s)) :
    ∀ᵐ r ∂volume.restrict (Ioc (age h t u) (age h t v)), p r := by
  rw [ae_restrict_iff' measurableSet_Ioc,ae_iff] at ha ⊢
  have hd : Differentiable ℝ (age h t) := fun s => (age_deriv h t s).differentiableAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn ha)
  intro r hr
  obtain ⟨hr,hp⟩ := not_imp.mp hr
  rw [← age_interval hh ht] at hr
  obtain ⟨s,hs,rfl⟩ := hr
  exact ⟨s,fun hf => hp (hf hs),rfl⟩

lemma age_fees (hh : 0 < h) (ht : 0 ≤ t)
    (he : ∀ᵐ s ∂volume.restrict (Ioc u v), (t+h-age h t s) * f (age h t s) = g s)
    (hi : IntegrableOn g (Ioc u v)) :
    IntegrableOn f (Ioc (age h t u) (age h t v)) ∧
      (∫ r in Ioc (age h t u) (age h t v), f r) = ∫ s in Ioc u v, g s := by
  rw [← age_interval hh ht]
  have hm := (age_monotone hh ht).monotone.monotoneOn (s := Ioc u v)
  have hd : ∀ x ∈ Ioc u v, HasDerivWithinAt (age h t) (t+h-age h t x) (Ioc u v) x :=
    fun x _ => (age_deriv h t x).hasDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm]
  exact ⟨Integrable.congr hi (Filter.EventuallyEq.symm he),integral_congr_ae he⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.age_interval
#print axioms StableHeat.Growth.Sampling.Quadratic.age_ae
#print axioms StableHeat.Growth.Sampling.Quadratic.age_fees

