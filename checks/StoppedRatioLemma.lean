import checks.OptionalHistory

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable (W : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include W


lemma ratio_optional (G : Bounded ℱ τ) :
    (fun w => Mₜ (τ w) w / m₀) =ᵐ[P]
      P[(fun w => Mₜ 1 w / m₀) | G.stop.measurableSpace] := by
  let _ := N.complete
  simp only [div_eq_inv_mul]
  have he := condExp_smul (μ := P) m₀⁻¹ (Mₜ 1) G.stop.measurableSpace
  refine EventuallyEq.trans ?_ he.symm
  filter_upwards [(endpoint W).optional G] with w h
  exact congrArg (fun z => m₀⁻¹ * z) h

lemma stopped_density (G : Bounded ℱ τ) (hA : MeasurableSet[G.stop.measurableSpace] A) :
    (Q₀).real A = ∫ w in A, Mₜ (τ w) w / m₀ ∂P := by
  have h₁ : MeasurableSet[ℱ 1] A := G.stop.measurableSpace_le_of_le_const
    (fun w => WithTop.coe_le_coe.mpr (G.mem w).2) _ hA
  rw [W.event ⟨zero_le_one,le_rfl⟩ h₁,integral_div,(endpoint W).mean_event G hA]

lemma conditional_jensen (G : Bounded ℱ τ) (hb : 0 ≤ b) :
    (fun w => Tangent.trunc b (Mₜ (τ w) w / m₀)) ≤ᵐ[P]
      P[(fun w => Tangent.trunc b (Mₜ 1 w / m₀)) | G.stop.measurableSpace] := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hn : ∀ᵐ w ∂P, Mₜ 1 w / m₀ ∈ Ici (0:ℝ) :=
    (H.capital_nn ht).mono fun _ hw => div_nonneg hw W.positive.le
  have hj := (Tangent.convex b).map_condExp_le G.stop.measurableSpace_le
    (Tangent.continuous b).continuousOn.lowerSemicontinuousOn hn isClosed_Ici
    ((H.cap_int ht).div_const m₀) (W.trunc_int ht hb)
  filter_upwards [hj,ratio_optional W G] with w h he
  rw [he]
  exact h

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.ratio_optional
#print axioms StableHeat.Growth.SourceStop.stopped_density
#print axioms StableHeat.Growth.SourceStop.conditional_jensen

