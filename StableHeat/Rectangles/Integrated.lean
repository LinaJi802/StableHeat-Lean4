import StableHeat.Rectangles.Moment
import StableHeat.Rectangles.Revenue

/-! Quantitative conversion of pointwise truncated first moments to
bounds on the expected jump mass. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R τ : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}
open SPDE.Dynkin
variable {B : Set (ℝ × ℝ)} {D₁ : Set ℝ}

lemma band_moment_eq {U : Ω → ℝ} (hm : Measurable U) (hn : ∀ w, 0 ≤ U w)
    (hD : MeasurableSet D₁) (hb : D₁ ⊆ Iic b) :
    (∫⁻ w in {w | U w ∈ D₁}, ENNReal.ofReal (U w) ∂P) =
    ENNReal.ofReal (∫ w in {w | U w ∈ D₁}, U w ∂P) := by
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ hn)).symm
  apply Integrable.of_bound hm.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem (show MeasurableSet {w | U w ∈ D₁} from hD.preimage hm)] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (hn w)]
  exact hb hw

lemma integrate_coeff (B : Set (ℝ × ℝ)) (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (C : ℝ) :
    ENNReal.ofReal (massFactor a*h⁻¹) *
      (∫⁻ _ in B, ENNReal.ofReal (C*h^Lambda a) ∂spacetime) =
      ENNReal.ofReal (massFactor a*C*h^(Lambda a-1)) * spacetime B := by
  rw [lintegral_const,Measure.restrict_apply_univ,← mul_assoc,
    ← ENNReal.ofReal_mul (mul_pos (massFactor_pos ha) (inv_pos.mpr hh)).le,
    rpow_sub hh,rpow_one]
  congr 2
  ring

omit m in
lemma jumpField_mono {D₂ : Set ℝ} (hu : D₁ ⊆ D₂)
    (a h B) (u : Density Ω) : jumpField a h B D₁ u ≤ jumpField a h B D₂ u := by
  intro q
  unfold jumpField
  apply Set.indicator_le_indicator_of_subset
  · intro q hq
    exact ⟨hq.1,hu hq.2⟩
  · exact fun _ => bot_le

omit [IsProbabilityMeasure P] in
lemma jumpMass_mono {D₂ : Set ℝ} (hu : D₁ ⊆ D₂) (N : Noise a P ℱ) (h B)
    (u : Density Ω) :
    (∫⁻ w, jumpMass N h B D₁ u w ∂P) ≤ ∫⁻ w, jumpMass N h B D₂ u w ∂P :=
  lintegral_mono fun w => lintegral_mono fun p => jumpField_mono hu a h B u (w,p)

theorem integrated_order (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hh : 0 < h) (hB : MeasurableSet B) (hc : 0 < c) (k K : ℝ)
    (hs : ∀ᵐ v ∂spacetime.restrict B,
      k*h^Lambda a ≤ (∫ w in {w | u v.1 w v.2 ∈ Icc (c*h^γ a) (h^γ a)}, u v.1 w v.2 ∂P) ∧
      (∫ w in {w | u v.1 w v.2 ∈ Ioc 0 (h^γ a)}, u v.1 w v.2 ∂P) ≤ K*h^Lambda a) :
    ENNReal.ofReal (massFactor a*k*h^(Lambda a-1)) * spacetime B ≤
      (∫⁻ w, jumpMass N h B (Icc (c*h^γ a) (h^γ a)) u w ∂P) ∧
    (∫⁻ w, jumpMass N h B (Icc (c*h^γ a) (h^γ a)) u w ∂P) ≤
      (∫⁻ w, jumpMass N h B (Ioc 0 (h^γ a)) u w ∂P) ∧
    (∫⁻ w, jumpMass N h B (Ioc 0 (h^γ a)) u w ∂P) ≤
      ENNReal.ofReal (massFactor a*K*h^(Lambda a-1)) * spacetime B := by
  have he : Icc (c*h^γ a) (h^γ a) ⊆ Ioc 0 (h^γ a) :=
    fun _ hz => ⟨(mul_pos hc (rpow_pos_of_pos hh _)).trans_le hz.1,hz.2⟩
  refine ⟨?_,jumpMass_mono he N h B u,?_⟩
  · rw [← integrate_coeff B ha hh,(expected_mass S ha hh hB measurableSet_Icc).2]
    apply mul_le_mul_right
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with v hv
    rw [band_moment_eq (S.predictable.sample _ _) (fun w => S.nonneg _ w _)
      measurableSet_Icc Icc_subset_Iic_self]
    exact ENNReal.ofReal_le_ofReal hv.1
  · rw [← integrate_coeff B ha hh,(expected_mass S ha hh hB measurableSet_Ioc).2]
    apply mul_le_mul_right
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with v hv
    rw [band_moment_eq (S.predictable.sample _ _) (fun w => S.nonneg _ w _)
      measurableSet_Ioc Ioc_subset_Iic_self]
    exact ENNReal.ofReal_le_ofReal hv.2

end StableHeat.Mix
