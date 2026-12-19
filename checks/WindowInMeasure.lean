import checks.RemainderEnergy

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

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}
open HalfLine (supNorm supNorm_bound)
variable {Iₙ Jₙ : ℕ → ℝ → Ω → ℝ} {Wₙ : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma in_measure_from_square (hy : MemLp Y 2 P) (hw : ∀ n, MemLp (Y - Wₙ n) 2 P)
    (he : Tendsto (fun n => ∫ w, (Y w - Wₙ n w)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Wₙ atTop Y := by
  have hu (n) : MemLp (Wₙ n) 2 P := by
    simpa only [sub_sub_cancel] using hy.sub (hw n)
  let X := fun n => (hu n).toLp (Wₙ n)
  have hl : Tendsto X atTop (𝓝 (hy.toLp Y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := he.sqrt
    simp only [sqrt_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    rw [← distance_square hy (hu n),sqrt_sq (dist_nonneg),dist_comm]
  exact ((tendstoInMeasure_of_tendsto_Lp hl).congr_left
    (fun n => (hu n).coeFn_toLp)).congr_right hy.coeFn_toLp

theorem win_converges (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hj : ∀ n, IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T (Jₙ n))
    (ht : t ∈ Icc 0 T) (hT : T ≤ 3) :
    TendstoInMeasure P (fun n => Jₙ n t) atTop (I t) := by
  have hh (n) : IntegralOn R.toNoise (remainderField R d μ n) t (I-Jₙ n) :=
    integral_subtract (initial_interval hi (ht.2.trans hT)) (initial_interval (hj n) ht.2)
      (fun _ _ => rfl)
  have he n := integral_on_isometry (hh n) ht.1 (remainder_known R d μ n)
    (remainder_square R ha hd μ ht.1 n)
  apply in_measure_from_square (bare_variance ha hd hi ⟨ht.1,ht.2.trans hT⟩).1 (fun n => (he n).1)
  exact (remainder_zero R ha hd μ ht.1).congr' (.of_forall fun n => (he n).2.symm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.in_measure_from_square
#print axioms Manuscript.Mesh.win_converges

