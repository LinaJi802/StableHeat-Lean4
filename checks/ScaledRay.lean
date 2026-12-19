import checks.UnshiftedLoss
import StableHeat.Geometric.Formula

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

lemma scaled_root (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    {b : ℝ → ℝ} (hb : ∀ y, 0 ≤ b y) (x z l : ℝ) :
    (b (x+√h*z))^(1/a) * (h^(3/(2*a))*l) =
      h^(1/(a-1)) * (rescale a h x b z)^(1/a) * l := by
  rw [← mul_assoc]
  exact congrArg (fun u => u*l) (root_scale ha hh (hb (x+√h*z)))

lemma scaled_tests (E : Geometric.Ground a) (x : ℝ) (hs : s < T)
    (hr : Represents μ φ) :
    let k := rescale a (T-s) x φ
    SPDE.eval μ (rayV a T x s) = SPDE.pair k (StableHeat.F a) ∧
    SPDE.eval μ (rayW E T x s) =
      (T-s)^(-ρ a (Lambda a)) * SPDE.pair k (G E) := by
  have he : p a - (Lambda a+1/2) = -ρ a (Lambda a) := by unfold ρ; ring
  simp only [hr.eval,rayV,rayW,pair_scale (sub_pos.mpr hs) a,he,sub_self,rpow_zero,
    one_mul,and_self]

lemma scaled_value (E : Geometric.Ground a) (x : ℝ) (hs : s < T)
    (hr : Represents μ φ) :
    let k := rescale a (T-s) x φ
    mixed (rayV a T x s) (rayW E T x s) μ =
      (T-s)^(-ρ a (Lambda a)) * exp (-SPDE.pair k (StableHeat.F a)) * SPDE.pair k (G E) := by
  obtain ⟨h₁,h₂⟩ := scaled_tests E x hs hr
  dsimp only
  rw [mixed,transform,h₁,h₂]
  ring

omit m in
theorem scaled_prior (E : Geometric.Ground a) (x : ℝ) (hs : s < T)
    (hr : Represents (preState X (s,w)) (u s w)) (z : ℝ × ℝ) :
    let k := rescale a (T-s) x (u s w)
    priorValue E T x X (w,s,z) =
      (T-s)^(-ρ a (Lambda a)) * exp (-SPDE.pair k (StableHeat.F a)) * SPDE.pair k (G E) :=
  scaled_value E x hs hr

omit m in
lemma shock_eq (a T : ℝ) (f : Surface) (u : SPDE.Density Ω) (w : Ω)
    (z : ℝ × ℝ) :
    shock a f u (w,T,z) = Geometric.hit a (f T) (u T w) z := rfl

end Details

end Manuscript

#print axioms Manuscript.Details.scaled_root
#print axioms Manuscript.Details.scaled_tests
#print axioms Manuscript.Details.scaled_value
#print axioms Manuscript.Details.scaled_prior
#print axioms Manuscript.Details.shock_eq

