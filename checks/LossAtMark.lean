import checks.MarkedBalance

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

def priorValue (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (q : Ω × Mark) :=
  Geometric.value (pastValue (previousEval X (rayV a T x)) q)
    (pastValue (previousEval X (rayW E T x)) q)

def afterValue (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω)
    (u : SPDE.Density Ω) (q : Ω × Mark) :=
  Geometric.value (pastValue (previousEval X (rayV a T x)) q + shock a (rayV a T x) u q)
    (pastValue (previousEval X (rayW E T x)) q + shock a (rayW E T x) u q)

def markedD (E : Geometric.Ground a) (T x ε : ℝ) (X Y : SPDE.Path Ω)
    (u v : SPDE.Density Ω) (q : Ω × Mark) :=
  Geometric.gap (priorValue E T x X q + ε) (priorValue E T x Y q + ε)
    (afterValue E T x X u q + ε) (afterValue E T x Y v q + ε)

def rayJump (E : Geometric.Ground a) (T x ε : ℝ) (X Y : SPDE.Path Ω) (s : ℝ) (w : Ω) :=
  jumpD (rayPrior E T x X s w) (rayPrior E T x Y s w) (rayM E T x X s w)
    (rayM E T x Y s w) ε

omit [IsProbabilityMeasure P] in
lemma jump_meas (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (T x ε : ℝ) :
    MarkReal ℱ (fun q => priorValue E T x X q + ε) ∧
    MarkReal ℱ (fun q => afterValue E T x X u q + ε) := by
  have hv := vv_meas ha T x
  have hw := ww_meas E T x
  have hv' := (earlier_eval (hx.segment T) ha hv).mark
  have hw' := (earlier_eval (hx.segment T) ha hw).mark
  have hp (I J : Fee Ω) (hi : MarkReal ℱ I) (hj : MarkReal ℱ J) :
      MarkReal ℱ (fun q => Geometric.value (I q) (J q) + ε) :=
    ((hi.unary (f := fun x => exp (-x)) measurable_id'.neg.exp).mul hj).add
      (MarkReal.const ℱ ε)
  exact ⟨hp _ _ hv' hw',hp _ _ (hv'.add (shock_mark hv hx.predictable a))
    (hw'.add (shock_mark hw hx.predictable a))⟩

omit [IsProbabilityMeasure P] in
lemma markedD_meas (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (T x ε : ℝ) :
    MarkReal ℱ (markedD E T x ε X Y u v) := by
  let _ := pred ℱ
  obtain ⟨h₁,h₂⟩ := jump_meas hx ha E T x ε
  obtain ⟨h₃,h₄⟩ := jump_meas hy ha E T x ε
  exact gap_meas h₁ h₃ h₂ h₄

omit m in
theorem actual_loss (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hs : s < T)
    (E : Geometric.Ground a) (x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) :
    let b := beforePair (rayPrior E T x X s w) (rayPrior E T x Y s w) ε
    let d := jumpPair (rayPrior E T x X s w) (rayPrior E T x Y s w)
      (rayM E T x X s w) (rayM E T x Y s w)
    psi (b.1+d.1) (b.2+d.2) - psi b.1 b.2 -
      (Geometric.slope b.1 b.2*d.1 + Geometric.slope b.2 b.1*d.2) =
        -rayJump E T x ε X Y s w ∧ 0 ≤ rayJump E T x ε X Y s w := by
  have h := (ray_data ha E x hs).2
  exact ⟨jump_loss (mixed_nn h _ _) (mixed_nn h _ _) (mixed_nn h _ _) (mixed_nn h _ _) he,
    jumpD_nn _ _ _ _ _⟩

end Details

end Manuscript

#print axioms Manuscript.Details.jump_meas
#print axioms Manuscript.Details.markedD_meas
#print axioms Manuscript.Details.actual_loss

