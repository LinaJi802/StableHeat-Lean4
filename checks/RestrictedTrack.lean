import checks.RestrictedState

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


lemma restricted_track (hr : r ∈ Icc (0:ℝ) T) (hm : ∀ s ∈ Icc (0:ℝ) T, Measurable[ℱ s] (X s))
    (hc : ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) T, Tendsto (fun v => X v w) (𝓝[Icc s T] s) (𝓝 (X s w))) :
    ∃ F : Ω × ℝ → ℝ, Measurable[(ℱ r).prod inferInstance] F ∧
      ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) r, F (w,s) = X s w := by
  let F (j : ℕ) (p : Ω × ℝ) := X (look r (Joint.Round.idx j p.2)) p.1
  have hh (j) : Measurable[(ℱ r).prod inferInstance] (F j) := by
    let _ := ℱ r
    refine Joint.Round.sample (Y := fun n p => X (look r n) p.1)
      ((Joint.Round.midx j).comp measurable_snd) fun n => ?_
    have ht := look_range hr.1 n
    exact ((hm _ (Icc_subset_Icc_right hr.2 ht)).mono (ℱ.mono ht.2) le_rfl).comp measurable_fst
  refine ⟨fun p => liminf (fun j => F j p) atTop,Measurable.liminf hh,?_⟩
  filter_upwards [hc] with w hw s hs
  have ht := Icc_subset_Icc_right hr.2 hs
  exact ((hw _ ht).comp ((look_limit hs).mono_right
    (nhdsWithin_mono _ (Icc_subset_Icc_right hr.2)))).liminf_eq

lemma GapModel.past_log [IsProbabilityMeasure P]
    (M : GapModel Q N T ρ X X₀ Y Y₀ J K E) (hr : r ∈ Icc (0:ℝ) T) (hs : 0 ≤ s) :
    ∃ F : Ω × ℝ → ℝ, Measurable[(ℱ r).prod inferInstance] F ∧
      ∀ᵐ w ∂Q, ∀ t ∈ Icc (0:ℝ) r, F (w,t) = signedLog N s X Y E t w :=
  restricted_track hr (fun _ ht => M.signed_read hs ht) (M.signed_right s)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.restricted_track
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.past_log

