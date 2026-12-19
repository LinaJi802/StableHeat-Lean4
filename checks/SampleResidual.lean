import checks.ResidualTest
import checks.VanishingReplacements

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {W : Ω → Measure StableHeat.Mark}

def loss (a : ℝ) (μ : SPDE.State) (φ : ℝ → ℝ) (l : ℕ)
    (q : Lone T × Measure StableHeat.Mark) :=
  residual a μ φ l (q.1,cellVector a T l φ q.2)

omit m in
lemma loss_range (a μ φ T l) (q : Lone T × Measure StableHeat.Mark) :
    loss a μ φ l q ∈ Icc (0:ℝ) 1 :=
  ⟨residual_nn _ _ _ _ _ _,residual_le _ _ _ _ _ _⟩

lemma loss_meas (ha : 0 < a) (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) (l) :
    Measurable (loss a μ φ l : Lone T × Measure StableHeat.Mark → ℝ) :=
  (residual_cont ha μ hT hφ l).measurable.comp (measurable_fst.prodMk
    ((cellVector_meas a T l hφ.meas).comp measurable_snd))

variable [IsProbabilityMeasure P]

theorem sample_loss (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ d in 𝓝[>] (0:ℝ), Budget P
      (fun w => loss a μ φ l (sampleField R μ T d w,R.N w)) (T*ε) := by
  filter_upwards [vanishing_replacements R ha μ hT hφ.meas
    (HalfLine.supNorm_bound hφ) hε] with l hl
  filter_upwards [self_mem_nhdsWithin,hl] with d hd hd'
  obtain ⟨I,J,K,hi,hj,hk,he,_,_⟩ := cutoff_paths R ha hd μ hT hφ
  refine ((hd' _ _ _ hi hj (hk l)).scale hT).mono
    ((loss_meas (zero_lt_one.trans ha.1) μ hT hφ l).comp
      ((sampleField_meas _ _ _ _).prodMk R.measurable))
    (ae_of_all _ fun _ => (loss_range _ _ _ _ _ _).1) ?_
  have hI := path_diff (reading_sample R ha hd μ T).represents (R.regular ha hd μ).toProcess hφ he
  have hK := grid_path ha hφ.meas (HalfLine.supNorm_bound hφ) (past_sample R ha hd μ T) hT (hk l)
  filter_upwards [hi.cadlag,(hk l).cadlag,hI,hK] with w h₁ h₂ h₃ h₄
  exact (min_le_right _ _).trans (peak_time hT h₁ h₂ h₃ h₄)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.loss_range
#print axioms Manuscript.Mesh.loss_meas
#print axioms Manuscript.Mesh.sample_loss

