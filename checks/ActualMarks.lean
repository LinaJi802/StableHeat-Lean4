import checks.LossAtMark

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

omit m in
lemma value_prior (hw : IsCadlag (fun r => X (max r 0) w)) {p : Mark} (hp : 0 < p.1)
    (E : Geometric.Ground a) (T x : ℝ) :
    priorValue E T x X (w,p) = rayPrior E T x X p.1 w := by
  simp only [priorValue,pastValue,previousEval,pre_eq hw hp]
  rfl

lemma actual_pair (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (x : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 < T → N.N w {p} ≠ 0 →
      priorValue E T x X (w,p) = rayPrior E T x X p.1 w ∧
      afterValue E T x X u (w,p) = rayM E T x X p.1 w := by
  filter_upwards [hx.cadlag,segment_at_atom (hx.segment T) hT,N.simple_marks]
    with w hw hj hn p ht hp
  obtain ⟨hs,hz⟩ := (hn.atom hp).1
  have he (f : Surface) (h : Data (f p.1)) :
      pastValue (previousEval X f) (w,p) + shock a f u (w,p) =
        SPDE.eval (X p.1 w) (f p.1) := by
    simp only [pastValue,previousEval,pre_eq hw hs,hj p ⟨ht.le,hp⟩,shock,bg,Growth.base,root]
    rw [Cut.place_eval _ _ (mul_nonneg (rpow_nonneg (hx.nonneg _ _ _) (1/a)) hz.le) h.toBB]
    ring
  refine ⟨value_prior hw hs E T x,?_⟩
  rw [afterValue,he _ (ray_data ha E x ht).1,he _ (ray_data ha E x ht).2]
  rfl

omit m in
lemma ray_cost (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (x : ℝ) (he : 0 ≤ ε) (hs : s < T) (X Y : SPDE.Path Ω) (w : Ω) :
    rayJump E T x ε X Y s w = Geometric.gap (rayPrior E T x X s w+ε)
      (rayPrior E T x Y s w+ε) (lifted E T x ε X s w) (lifted E T x ε Y s w) :=
  jumpD_gap (mixed_nn (ray_data ha E x hs).2 _ _) (mixed_nn (ray_data ha E x hs).2 _ _)
    he _ _

theorem actual_marks (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 < T → N.N w {p} ≠ 0 → ∀ ε ≥ 0,
      markedD E T x ε X Y u v (w,p) = rayJump E T x ε X Y p.1 w := by
  filter_upwards [actual_pair hx ha E x hT,actual_pair hy ha E x hT] with w h g p ht hp ε he
  rw [markedD,(h p ht hp).1,(g p ht hp).1,(h p ht hp).2,(g p ht hp).2,ray_cost ha E x he ht]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.value_prior
#print axioms Manuscript.Details.actual_pair
#print axioms Manuscript.Details.ray_cost
#print axioms Manuscript.Details.actual_marks

