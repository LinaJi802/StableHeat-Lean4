import checks.WindowOne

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
lemma remainder_bound (R : Rain a P ℱ) (d μ n T) (q : Ω × StableHeat.Mark) :
    ‖squareField (segmentField (remainderField R d μ n) 0 T) q‖ ≤
      squareField (segmentField (bare R d μ) 0 T) q := by
  rw [squareField,squareField,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    remainder_factor,mul_pow]
  have h := win_bounds n q.2.2.1
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h.1,h.2])

lemma remainder_square (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (n : ℕ) :
    MemLp (uncurry (segmentField (remainderField R d μ n) 0 T)) 2
      (P.prod (StableHeat.intensity a)) := by
  have hm := ((remainder_known R d μ n).segment 0 T).meas
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  exact (bare_square R ha hd μ hT).integrable_sq.mono'
    (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ (remainder_bound R d μ n T))

theorem remainder_zero (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ q, squareField (segmentField (remainderField R d μ n) 0 T) q
      ∂P.prod (StableHeat.intensity a)) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := Ω × StableHeat.Mark) (G := ℝ) (μ := P.prod (StableHeat.intensity a))]
  refine tendsto_integral_of_dominated_convergence
    (squareField (segmentField (bare R d μ) 0 T))
    (fun n => (remainder_square R ha hd μ hT n).integrable_sq.1)
    (bare_square R ha hd μ hT).integrable_sq
    (fun n => ae_of_all _ (remainder_bound R d μ n T)) (ae_of_all _ fun q => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [win_eventual q.2.2.1] with n hn
  rw [squareField,remainder_factor,hn,sub_self,zero_mul,zero_pow (by norm_num : 2 ≠ 0)]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.remainder_bound
#print axioms Manuscript.Mesh.remainder_square
#print axioms Manuscript.Mesh.remainder_zero

