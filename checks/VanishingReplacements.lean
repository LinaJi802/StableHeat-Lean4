import checks.CutoffPaths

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
variable [IsProbabilityMeasure P]

theorem vanishing_replacements (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ I J K,
      IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I →
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T J →
      IntegralOn R.toNoise (tested a φ (historyAverage l (sampleField R μ T d))) T K →
      Budget P (peak (I-K) T) ε := by
  filter_upwards [uniform_history_error R ha μ hT hφ hb (half_pos hε)] with l hl
  filter_upwards [self_mem_nhdsWithin,(errorOne_limit ha.2 c T μ).eventually
    (gt_mem_nhds (half_pos hε))] with d hd he I J K hi hj hk
  have h₁ := (two_replacements R ha hd μ hT hφ hb hi hj hk).1
  have h₂ := hl _ hd J K hj hk
  refine (((h₁.bigger he.le).add h₂).bigger (by linarith : ε/2+ε/2 ≤ ε)).mono
    (peak_meas_sub hi hk hT) (ae_of_all _ (peak_nonneg _ _)) ?_
  filter_upwards [hi.cadlag,hj.cadlag,hk.cadlag] with w hx hy hz
  exact peak_triangle hx hy hz hT

theorem limiting_paths (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hφ : SPDE.Test φ) (hp : PastField ℱ F)
    (hn : ∀ᵐ w ∂P, Positive (F w)) (hm : Measurable F)
    (he : Integrable (fun w => ‖F w‖) P) :
    ∃ V : SPDE.Density Ω, ∃ I : ℝ → Ω → ℝ, ∃ K : ℕ → ℝ → Ω → ℝ,
      Reading P ℱ V F ∧ IntegralOn N (tested a φ V) T I ∧
      (∀ l, IntegralOn N (tested a φ (historyAverage l F)) T (K l)) ∧
      Tendsto (fun l => ∫ w, peak (I-K l) T w ∂P) atTop (𝓝 0) := by
  obtain ⟨κ,_,hu⟩ := reading_limit hp hn hm he
  have hb := HalfLine.supNorm_bound hφ
  obtain ⟨I,hi⟩ := (two_processes N ha hT hφ.meas hb hu
    (C := ∫ w, ‖F w‖ ∂P) ⟨ae_of_all _ fun _ => norm_nonneg _,he,le_rfl⟩).1
  choose K hk using delayed_process N ha hT hφ.meas hb hp hm hn he
  exact ⟨_,I,K,hu,hi,hk,history_error_limit ha hT hφ.meas hb hu hp hm he hi hk⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.vanishing_replacements
#print axioms Manuscript.Mesh.limiting_paths

