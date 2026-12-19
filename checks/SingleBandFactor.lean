import checks.CandidateSkeleton

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

open Manuscript.Marks (rank rank_meas rank_borel)
lemma band_flag (ha : a ∈ Ioo (1:ℝ) 2) (j) (hB : MeasurableSet B) :
    (∫⁻ z in fullBand a j, flag (rank a j z ∈ B) ∂nu a) =
      nu a (fullBand a j) * uniform B :=
  (flag_integral _ (I := fun z => rank a j z ∈ B) ((rank_meas a j) hB)).trans
    (rank_borel ha j hB)

lemma band_factor (ha : a ∈ Ioo (1:ℝ) 2) (j) (hB : MeasurableSet B)
    (G : Mark → ℝ≥0∞) (hG : ∀ {p q}, SameSite a j p q → G p = G q)
    (t x : ℝ) :
    (∫⁻ z, flag (eligible a j (t,x,z)) * (flag (rank a j z ∈ B) * G (t,x,z)) ∂nu a) =
      uniform B * ∫⁻ z, flag (eligible a j (t,x,z)) * G (t,x,z) ∂nu a := by
  by_cases h : (t,x) ∈ box
  · have he z : eligible a j (t,x,z) ↔ z ∈ fullBand a j := and_iff_right h
    have hr : radius a j ∈ fullBand a j := by
      rw [fullBand_eq (zero_lt_one.trans ha.1)]
      exact ⟨le_rfl,by linarith [radius_pos a j]⟩
    let C := G (t,x,radius a j)
    have hc : (fun z => G (t,x,z)) =ᵐ[(nu a).restrict (fullBand a j)] fun _ => C := by
      filter_upwards [ae_restrict_mem (full_meas a j)] with z hz
      exact hG ⟨⟨h,hz⟩,⟨h,hr⟩,rfl,rfl⟩
    simp_rw [fun z => flag_eq (he z)]
    rw [flag_set _ (I := fun z => z ∈ fullBand a j) (full_meas a j),
      flag_set _ (I := fun z => z ∈ fullBand a j) (full_meas a j),
      show {e | e ∈ fullBand a j} = fullBand a j from rfl,
      lintegral_congr_ae hc,lintegral_const,Measure.restrict_apply_univ]
    have hf : Measurable (fun z => flag (rank a j z ∈ B)) :=
      mflag ((rank_meas a j) hB)
    trans ∫⁻ z in fullBand a j, flag (rank a j z ∈ B) * C ∂nu a
    · exact lintegral_congr_ae (hc.mono fun z hz => congrArg (flag (rank a j z ∈ B) * ·) hz)
    rw [lintegral_mul_const _ hf,band_flag ha j hB]
    ac_rfl
  simp [eligible,h,flag]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.band_flag
#print axioms StableHeat.Selection.Randomized.band_factor

