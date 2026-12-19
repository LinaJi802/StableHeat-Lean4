import checks.RightLossLimit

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

def activeTimes (E : Geometric.Ground a) (T x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) :=
  {s : ℝ | s ∈ Ioo (0:ℝ) T ∧ 0 < rayPrior E T x X s w * rayPrior E T x Y s w}

def jumpSquare (E : Geometric.Ground a) (T x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) (s : ℝ) :=
  let b := rayPrior E T x X s w
  let c := rayPrior E T x Y s w
  √(b*c) * (√(rayM E T x X s w / b) - √(rayM E T x Y s w / c))^2

def activeSum (E : Geometric.Ground a) (T x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) :=
  ∑' s : activeTimes E T x X Y w, ENNReal.ofReal (jumpSquare E T x X Y w s)

omit m in
theorem active_sum (E : Geometric.Ground a) (T x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) :
    sumJumps E T x 0 X Y (Ioo 0 T) w = (1/2:ℝ≥0∞) * activeSum E T x X Y w := by
  let R := activeTimes E T x X Y w
  let f (s : Ioo (0:ℝ) T) := ENNReal.ofReal (rayJump E T x 0 X Y s w)
  let ι : R → Ioo (0:ℝ) T := fun s => ⟨s.val,s.property.1⟩
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext (congrArg (fun r : Ioo (0:ℝ) T => r.val) h)
  have hs : Function.support f ⊆ Set.range ι := by
    intro s hu
    by_cases hp : 0 < rayPrior E T x X s w * rayPrior E T x Y s w
    · exact ⟨⟨s.val,s.property,hp⟩,rfl⟩
    exact (hu (by simp [f,rayJump,jumpD,hp])).elim
  refine (hi.tsum_eq hs).symm.trans ?_
  rw [activeSum,← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  simp only [f,ι,rayJump,jumpD,add_zero,ite_eq_left s.property.2,psi,jumpSquare]
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  simp

def expectedJumps (P : Measure Ω) (E : Geometric.Ground a) (T x : ℝ)
    (X Y : SPDE.Path Ω) (ε : ℝ) :=
  ∫⁻ w, sumJumps E T x ε X Y (Ioo 0 T) w ∂P

theorem fatou_jumps (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    expectedJumps P E T x X Y 0 ≤ liminf (expectedJumps P E T x X Y) (𝓝[>] 0) := by
  have hi := lintegral_liminf_le' (u := 𝓝[>] (0:ℝ))
    (f := fun e => sumJumps E T x (max e 0) X Y (Ioo 0 T))
    (fun _ => jump_measurable hx hy ha E x hT (le_max_right _ _))
  refine le_trans (lintegral_mono ?_) (hi.trans (le_of_eq (liminf_congr ?_)))
  · intro w
    exact sum_jump_limit
      (fun r : Ioo (0:ℝ) T => rayPrior E T x X r w)
      (fun r => rayPrior E T x Y r w)
      (fun r => rayM E T x X r w) (fun r => rayM E T x Y r w)
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [max_eq_left (le_of_lt he)]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.active_sum
#print axioms Manuscript.Details.fatou_jumps

