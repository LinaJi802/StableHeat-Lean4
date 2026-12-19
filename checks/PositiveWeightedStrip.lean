import checks.Averaged
import checks.PrimitiveProduct

noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory Growth
variable {H x : ℝ} {k D G J e f : ℝ → ℝ}

lemma Increment.scalar_on (b : Increment D G J) (hx : 0 < x) (ht : x ≤ H) (hu : H ≤ 1) :
    Scalar x H D (fun r => J r-G r) := by
  have hJ := (b.localInt x ⟨hx,ht.trans hu⟩).mono_set (Ioc_subset_Ioc_right hu)
  have hG := b.input.mono_set (Ioc_subset_Ioc hx.le hu)
  have he (r) (hr : r ∈ Icc x H) : D r-D x = ∫ z in Ioc x r, J z-G z := by
    rw [integral_sub (hJ.mono_set (Ioc_subset_Ioc_right hr.2))
      (hG.mono_set (Ioc_subset_Ioc_right hr.2))]
    linarith only [b.eqn _ _ hx hr.1 (hr.2.trans hu)]
  obtain ⟨ha,hd⟩ := Physical.from_intervals ht (hJ.sub hG) he
  exact ⟨ha,by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hd⟩

lemma factor_integrable (hx : 0 < H) (hn : ∀ r > 0, 0 ≤ k r)
    (hk : IntegrableOn k (Ioc 0 H)) (hf : IntegrableOn f (Ioc 0 H)) :
    IntegrableOn (fun r => factor k r*f r) (Ioc 0 H) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hf).continuousOn_mul
      (factor_scalar hx hn hk).ac.continuousOn)

/-- Weighted product estimate on each compact strip separated from zero. -/
theorem Increment.weighted_between (b : Increment D G J) (hx : 0 < x) (ht : x ≤ H)
    (hu : H ≤ 1) (hn : ∀ r > 0, 0 ≤ k r) (hk : IntegrableOn k (Ioc 0 H))
    (he : IntegrableOn e (Ioc 0 H)) (hJ : ∀ h ∈ Ioc 0 H, J h ≤ k h*D h + e h) :
    (∫ r in Ioc x H, factor k r * G r) ≤
      factor k x * D x - factor k H * D H + ∫ r in Ioc x H, factor k r * e r := by
  have hH := hx.trans_le ht
  have hs := (factor_scalar hH hn hk).on hx.le ht le_rfl
  have hp := hs.mul (b.scalar_on hx ht hu)
  have h₀ := hp.int ht
  have hm : Ioc x H ⊆ Ioc (0:ℝ) H := Ioc_subset_Ioc_left hx.le
  have h₁ := (factor_integrable hH hn hk (b.input.mono_set (Ioc_subset_Ioc_right hu))).mono_set hm
  have h₂ := (factor_integrable hH hn hk he).mono_set hm
  have hh := integral_mono_ae (h₀.add h₁) h₂ (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (hJ r (hm hr)) (show 0 ≤ factor k r from (exp_pos _).le)])
  rw [integral_add' h₀ h₁,hp.integral ht] at hh
  linarith only [hh]

end StableHeat.Balance

#print axioms StableHeat.Balance.Increment.scalar_on
#print axioms StableHeat.Balance.factor_integrable
#print axioms StableHeat.Balance.Increment.weighted_between
