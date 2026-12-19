import StableHeat.Rectangles.JumpSize
import StableHeat.Compensation.Tonelli

/-! Expected actual mass on a measurable space-time set B and a
measurable density range D₁. Both indicators use the predictable density. -/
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

def jumpField (a h : ℝ) (B : Set (ℝ × ℝ)) (D₁ : Set ℝ) (u : Density Ω) : Ω × Mark → ℝ≥0∞ :=
  {q : Ω × Mark | (q.2.1,q.2.2.1) ∈ B ∧ u q.2.1 q.1 q.2.2.1 ∈ D₁}.indicator
    (fun q => bandSize a h (root a (u q.2.1 q.1 q.2.2.1)*q.2.2.2))

def jumpMass (N : Noise a P ℱ) (h : ℝ) (B : Set (ℝ × ℝ)) (D₁ : Set ℝ)
    (u : Density Ω) (w : Ω) : ℝ≥0∞ :=
  ∫⁻ p, jumpField a h B D₁ u (w,p) ∂N.N w

lemma jumpField_meas (a h : ℝ) (hp : Predictable ℱ u)
    (hB : MeasurableSet B) (hD : MeasurableSet D₁) :
    Measurable[predict ℱ] (jumpField a h B D₁ u) := by
  let _ := predict ℱ
  have hu := predict_field hp
  have hr := predict_mark ℱ
  exact ((bandSize_meas a h).comp ((hu.pow (measurable_const (a := 1/a))).mul hr.snd.snd)).indicator
    (((hr.fst.prodMk hr.snd.fst) hB).inter (hu hD))

omit [IsProbabilityMeasure P] in
lemma integrate_mark (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hD : MeasurableSet D₁) (B) (z : ℝ × ℝ) :
    (∫⁻ w, ∫⁻ r, jumpField a h B D₁ u (w,z.1,z.2,r) ∂nu a ∂P) =
      ENNReal.ofReal (massFactor a*h⁻¹) *
      B.indicator (fun v => ∫⁻ w in {w | u v.1 w v.2 ∈ D₁}, ENNReal.ofReal (u v.1 w v.2) ∂P) z := by
  by_cases hb : z ∈ B
  · rw [indicator_of_mem hb,← lintegral_indicator (show MeasurableSet {w | u z.1 w z.2 ∈ D₁} from
        hD.preimage (S.predictable.sample _ _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    by_cases hw : u z.1 w z.2 ∈ D₁
    · simpa [jumpField,indicator,hb,hw] using
        physical_mass ha hh (S.nonneg z.1 w z.2)
    · simp [jumpField,indicator,hb,hw]
  · simp [jumpField,indicator,hb]

theorem expected_mass (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hh : 0 < h) (hB : MeasurableSet B) (hD : MeasurableSet D₁) :
    AEMeasurable (jumpMass N h B D₁ u) P ∧
      (∫⁻ w, jumpMass N h B D₁ u w ∂P) =
      ENNReal.ofReal (massFactor a*h⁻¹) *
      ∫⁻ v in B, ∫⁻ w in {w | u v.1 w v.2 ∈ D₁}, ENNReal.ofReal (u v.1 w v.2) ∂P ∂spacetime := by
  have hm := jumpField_meas a h S.predictable hB hD
  obtain ⟨hi,he⟩ := N.compensation hm
  refine ⟨hi,he.trans ((intensity_tonelli a (hm.mono (predict_le ℱ) le_rfl)).trans ?_)⟩
  rw [← lintegral_indicator hB,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr (integrate_mark S ha hh hD B)

end StableHeat.Mix
