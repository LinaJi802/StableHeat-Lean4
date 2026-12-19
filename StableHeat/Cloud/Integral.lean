import StableHeat.Cloud.Generate

/-! Integrating measurable real-valued functions on a configuration.
The last identities include integrability of the random sum. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function Filter Real
open scoped ENNReal
variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

lemma mreal {b : S → Config E} (hb : Measurable b) {F : S → E → ℝ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun s => ∫ x, F s x ∂N (b s)) := by
  let u := fun s => ∫⁻ x, ENNReal.ofReal (F s x) ∂N (b s)
  let v := fun s => ∫⁻ x, ENNReal.ofReal (-F s x) ∂N (b s)
  let w := fun s => ∫⁻ x, ‖F s x‖ₑ ∂N (b s)
  have hu : Measurable u := mN hb (F := fun s x => ENNReal.ofReal (F s x)) hm.ennreal_ofReal
  have hv : Measurable v := mN hb (F := fun s x => ENNReal.ofReal (-F s x)) hm.neg.ennreal_ofReal
  have hw : Measurable w := mN hb (F := fun s x => ‖F s x‖ₑ) hm.eNorm
  have he (s) : (∫ x, F s x ∂N (b s)) = if w s < ∞ then (u s).toReal-(v s).toReal else 0 := by
    split_ifs with h
    · have hf : Measurable (F s) := hm.comp (measurable_const.prodMk measurable_id')
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr h⟩
    · exact integral_undef (fun hi => h (hasFiniteIntegral_iff_eNorm.mp hi.2))
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt hw measurable_const)
    (hu.ennreal_toReal.sub hv.ennreal_toReal) measurable_const

lemma mraw {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Config E => ∫ x, f x ∂N ω) :=
  mreal measurable_id' (F := fun _ => f) (hf.comp measurable_snd)

variable (m : Measure E) [SigmaFinite m] {F : Config E → E → ℝ}

lemma shifted_int (h : Measurable (uncurry F))
    (hi : Integrable (fun p : Config E × E => F (add m p.1 p.2) p.2) ((prob m).prod m)) :
    ∀ᵐ ω ∂prob m, Integrable (F ω) (N ω) := by
  have he := insertion m (F := fun ω x => ‖F ω x‖ₑ) h.eNorm
  have ht := hasFiniteIntegral_iff_eNorm.mp hi.2
  rw [lintegral_prod _ hi.aemeasurable.eNorm] at ht
  have hu := ae_lt_top (mN measurable_id' (F := fun ω x => ‖F ω x‖ₑ) h.eNorm) (he.trans_lt ht).ne
  exact hu.mono fun ω hw => ⟨(show Measurable (F ω) from
    h.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr hw⟩

lemma signed_eq {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
      (hf : Integrable f μ) :
      (∫ x, f x ∂μ) = (∫ x, max (f x) 0 ∂μ) - (∫ x, max (-f x) 0 ∂μ) := by
    have iu : Integrable (fun x => max (f x) 0) μ := hf.pos_part
    have iv : Integrable (fun x => max (-f x) 0) μ := hf.neg.pos_part
    rw [← integral_sub iu iv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rcases le_total (f x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

lemma integral_transfer (h : Measurable (uncurry F))
    (hi : Integrable (fun p : Config E × E => F (add m p.1 p.2) p.2) ((prob m).prod m)) :
    (∀ᵐ ω ∂prob m, Integrable (F ω) (N ω)) ∧
    Integrable (fun ω => ∫ x, F ω x ∂N ω) (prob m) ∧
    (∫ ω, ∫ x, F ω x ∂N ω ∂prob m) =
      ∫ p, F (add m p.1 p.2) p.2 ∂(prob m).prod m := by
  have hb := shifted_int m h hi
  have hp (G : Config E → E → ℝ) (hg : Measurable (uncurry G))
      (hj : Integrable (fun p : Config E × E => G (add m p.1 p.2) p.2) ((prob m).prod m))
      (hn : ∀ ω x, 0 ≤ G ω x) :
      Integrable (fun ω => ∫ x, G ω x ∂N ω) (prob m) ∧
      (∫ ω, ∫ x, G ω x ∂N ω ∂prob m) = ∫ p, G (add m p.1 p.2) p.2 ∂(prob m).prod m := by
    have hv := mreal measurable_id' hg
    have hu : 0 ≤ᵐ[prob m] (fun ω => ∫ x, G ω x ∂N ω) :=
      ae_of_all _ fun _ => integral_nonneg (hn _)
    have he := insertion m (F := fun ω x => ENNReal.ofReal (G ω x)) hg.ennreal_ofReal
    rw [← lintegral_prod (fun p : Config E × E => ENNReal.ofReal (G (add m p.1 p.2) p.2))
      hj.aemeasurable.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hj
        (ae_of_all _ fun _ => hn _ _)] at he
    have hk := shifted_int m hg hj
    have hl : (∫⁻ ω, ENNReal.ofReal (∫ x, G ω x ∂N ω) ∂prob m) =
        ENNReal.ofReal (∫ p, G (add m p.1 p.2) p.2 ∂(prob m).prod m) :=
      (lintegral_congr_ae (hk.mono fun ω hω => ofReal_integral_eq_lintegral_ofReal hω
        (ae_of_all _ (hn ω)))).trans he
    refine ⟨⟨hv.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hu).mpr
      (hl.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hu hv.aestronglyMeasurable,hl,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => hn _ _)]
  obtain ⟨iu,eu⟩ := hp (fun ω x => max (F ω x) 0) (h.max measurable_const)
    hi.pos_part (fun _ _ => le_max_right _ _)
  obtain ⟨iv,ev⟩ := hp (fun ω x => max (-F ω x) 0) (h.neg.max measurable_const)
    hi.neg.pos_part (fun _ _ => le_max_right _ _)
  have he : (fun ω => ∫ x, F ω x ∂N ω) =ᵐ[prob m]
      (fun ω => (∫ x, max (F ω x) 0 ∂N ω) - (∫ x, max (-F ω x) 0 ∂N ω)) :=
    hb.mono fun _ hw => signed_eq hw
  refine ⟨hb,(iu.sub iv).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub iu iv,eu,ev,signed_eq hi]

end StableHeat.Cloud
