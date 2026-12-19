import checks.ScaledRay

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid

lemma relative_step {z y ξ ζ : ℝ} (hy : 0 < y) :
    1 + (Geometric.value (z+ξ) (y+ζ) - Geometric.value z y) / Geometric.value z y =
      exp (-ξ) * (1+ζ/y) := by
  have hp : 0 < Geometric.value z y := mul_pos (exp_pos _) hy
  rw [increment_ratio _ _ _ hy]
  field_simp
  ring

lemma scaled_step (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hs : s < T) (hr : Represents μ φ) (z : ℝ × ℝ) :
    let b := mark a (T-s) x z
    exp (-Geometric.hit a (rayV a T x s) φ b) *
      (1 + Geometric.hit a (rayW E T x s) φ b / SPDE.eval μ (rayW E T x s)) =
        jumpRatio E (rescale a (T-s) x φ) z := by
  have hh := sub_pos.mpr hs
  have he : p a - (Lambda a+1/2) = -ρ a (Lambda a) := by unfold ρ; ring
  have hp := rpow_pos_of_pos hh (-ρ a (Lambda a))
  dsimp only
  rw [(scaled_tests E x hs hr).2,rayV,rayW,hit_scale ha hh hr.nn,
    hit_scale ha hh hr.nn,sub_self,rpow_zero,one_mul,he,mul_div_mul_left _ _ hp.ne']
  rfl

omit m in
theorem scaled_jump (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hs : s < T) (hr : Represents (preState X (s,w)) (u s w)) (z : ℝ × ℝ)
    (hp : 0 < SPDE.pair (rescale a (T-s) x (u s w)) (G E)) :
    let b := mark a (T-s) x z
    let q := (w,s,b)
    let d := afterValue E T x X u q - priorValue E T x X q
    1 + d / priorValue E T x X q =
      exp (-Geometric.hit a (rayV a T x s) (u s w) b) *
        (1 + Geometric.hit a (rayW E T x s) (u s w) b /
          SPDE.eval (preState X (s,w)) (rayW E T x s)) ∧
    1 + d / priorValue E T x X q = jumpRatio E (rescale a (T-s) x (u s w)) z := by
  have h₀ : 0 < SPDE.eval (preState X (s,w)) (rayW E T x s) := by
    rw [(scaled_tests E x hs hr).2]
    exact mul_pos (rpow_pos_of_pos (sub_pos.mpr hs) _) hp
  dsimp only [afterValue,priorValue,pastValue,previousEval]
  rw [relative_step h₀,shock_eq,shock_eq]
  exact ⟨rfl,scaled_step ha E x hs hr z⟩

end Details

end Manuscript

#print axioms Manuscript.Details.relative_step
#print axioms Manuscript.Details.scaled_step
#print axioms Manuscript.Details.scaled_jump

