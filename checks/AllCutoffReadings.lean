import checks.AllCutoffPower

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

open Manuscript.Mesh Manuscript.Details

theorem Weak.reading (he : Weak N d X u) (h : Paper.Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t) :
    ∃ F : Ω → Lone t, Reading P ℱ u F ∧ Budget P (fun w => ‖F w‖) (t * mass μ) := by
  have hi : ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip t) :=
    (h.restrict t).panel_mass.mono (fun _ hw => (hw t le_rfl).int)
  refine ⟨fun w => pack t (Joint.panel u w),
    ⟨h.predictable,packed_represents hi,ae_of_all _ fun w =>
      packed_positive (fun z => h.nonneg z.1 w z.2)⟩,
    Budget.of_cap (pack_meas t (Joint.mpanel h.predictable)).norm
      (ae_of_all _ fun _ => norm_nonneg _) (mul_nonneg ht (mass_nn _)) ?_⟩
  have hb := (field_occupation P t h.predictable).trans_le (he.power h ha hd t)
  rw [lintegral_prod _
    (show Measurable (fun p : Ω × ℝ × ℝ => ENNReal.ofReal (Joint.panel u p.1 p.2))
      from (Joint.mpanel h.predictable).ennreal_ofReal).aemeasurable] at hb
  rw [ENNReal.ofReal_mul ht,mul_comm]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hb
  filter_upwards [hi] with w hw
  rw [packed_mass hw]
  exact lintegral_congr fun z => congrArg _ (abs_of_nonneg (h.nonneg z.1 w z.2))

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Weak.reading

