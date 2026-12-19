import StableHeat.Cloud.Full

/-! The Mecke identity for arbitrary σ-finite intensity. This will let
us compare changes of marks without enumerating random stopping times. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m]
  {F : Config E → E → ℝ≥0∞}

lemma shift (hm : Measurable (Function.uncurry F)) :
    Measurable (fun p : Config E × E => F (add m p.1 p.2) p.2) :=
  hm.comp ((madd m measurable_fst measurable_snd).prodMk measurable_snd)

lemma one_bin (hm : Measurable (Function.uncurry F)) (i : ℕ) :
    (∫⁻ ω, ∫⁻ x, F ω x ∂(ω i : Measure E) ∂prob m) =
      ∫⁻ ω, ∫⁻ x, F (add m ω x) x ∂part m i ∂prob m := by
  rw [prob,replace_lintegral (dist m) i (mbin (measurable_pi_apply i) hm)]
  conv_rhs => rw [replace_lintegral (dist m) i (shift m hm).lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  simp only [update_self]
  let g := fun (b : Bin E) x => F (update ω i b) x
  have hk : Measurable (uncurry g) :=
    hm.comp ((mupdate measurable_const i measurable_fst).prodMk measurable_snd)
  refine (mecke (part m i) hk).trans (lintegral_congr fun b => ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := m) (marea m i)] with x hx
  have he := (spanningSetsIndex_eq_iff m).mpr hx
  simp only [g,add,he,injectAt,update_self,update_idem]

theorem insertion (hm : Measurable (Function.uncurry F)) :
    (∫⁻ ω, ∫⁻ x, F ω x ∂N ω ∂prob m) = ∫⁻ ω, ∫⁻ x, F (add m ω x) x ∂m ∂prob m := by
  have he (ω) : (∫⁻ x, F (add m ω x) x ∂m) =
      ∑' i, ∫⁻ x, F (add m ω x) x ∂part m i := by
    rw [← lintegral_sum_measure _ (part m),sum_parts]
  simp_rw [he,N,lintegral_sum_measure]
  have h₁ (i : ℕ) : AEMeasurable (fun ω => ∫⁻ x, F ω x ∂(ω i : Measure E)) (prob m) :=
    (mbin (b := fun ω : Config E => ω i) (measurable_pi_apply i) hm).aemeasurable
  have h₂ (i : ℕ) : AEMeasurable (fun ω => ∫⁻ x, F (add m ω x) x ∂part m i) (prob m) :=
    ((shift m hm).lintegral_prod_right' (ν := part m i)).aemeasurable
  exact (lintegral_tsum h₁).trans ((tsum_congr (one_bin m hm)).trans (lintegral_tsum h₂).symm)

theorem campbell (hm : Measurable (Function.uncurry F)) :
    (∫⁻ ω, ∫⁻ x, F ω x ∂N ω ∂prob m) = ∫⁻ x, ∫⁻ ω, F (add m ω x) x ∂prob m ∂m := by
  rw [insertion m hm]
  exact lintegral_lintegral_swap (shift m hm).aemeasurable

theorem first {f : E → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ ω, ∫⁻ x, f x ∂N ω ∂prob m) = ∫⁻ x, f x ∂m := by
  rw [insertion m (F := fun _ => f) (hm.comp measurable_snd)]
  simp

end StableHeat.Cloud
