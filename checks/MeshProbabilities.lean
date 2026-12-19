import checks.RandomGrid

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
variable [IsProbabilityMeasure P]

lemma markov {Y : Ω → ℝ} (h : Budget P Y C) (hv : 0 < v) (he : C ≤ v*c) :
    P.real {w | v < Y w} ≤ c := by
  apply le_of_mul_le_mul_left _ hv
  have hm : P.real {w | v < Y w} ≤ P.real {w | v ≤ Y w} :=
    measureReal_mono fun w h' => (show v < Y w from h').le
  exact (mul_le_mul_of_nonneg_left hm hv.le).trans
    ((mul_meas_ge_le_integral_of_nonneg h.nn h.int v).trans (h.le.trans he))

def sizeFailure (X : Ω → Lone T) (C : ℝ) := {w | C < ‖X w‖}
def gridFailure (X : Ω → Lone T) (l k : ℕ) :=
  {w | step k < ‖X w - operator T l 0 (X w)‖}

theorem mesh_probabilities (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C > 0, ∃ l : ℕ → ℕ, ∀ d > 0,
      P.real (sizeFailure (sampleField R μ T d) C) ≤ ε/2 ∧
      ∀ k : ℕ, P.real (gridFailure (sampleField R μ T d) (l k) k) ≤ ε * step (k+1) := by
  have hm := mul_nonneg hT (mass_nn μ)
  have hv := half_pos hε
  let C := 1 + T * mass μ / (ε/2)
  have hc : 0 < C := by unfold C; positivity
  have he : T * mass μ ≤ C * (ε/2) := by
    rw [show C = _ from rfl,add_mul,div_mul_cancel₀ _ hv.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hs (k) := sample_approx R ha μ hT
    (mul_pos (step_pos k) (mul_pos hε (step_pos (k+1))))
  choose l hl using fun k => (hs k).exists
  refine ⟨C,hc,l,fun d hd => ⟨markov (sample_mass R ha hd μ hT) hc he,fun k => ?_⟩⟩
  have hi := hl k d hd 0 (by rw [norm_zero]; exact (step_pos _).le)
  have hb := markov hi (step_pos k) le_rfl
  simpa only [gridFailure,← dist_eq_norm,dist_comm] using hb

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.markov
#print axioms Manuscript.Mesh.mesh_probabilities

