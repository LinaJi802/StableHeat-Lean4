import checks.DualTransit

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

def pairEnergy (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (w : Ω) (l r : ℝ) :=
  sqEdge (currentExp X (rayV a T x)) w l r + sqEdge (currentExp X (rayW E T x)) w l r

def four (E : Geometric.Ground a) (T x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) (l r : ℝ) :=
  pairEnergy E T x X w l r + pairEnergy E T x Y w l r

lemma two_squares (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (x : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    {W : Ω → ℝ} (hw : Weight ℱ P s W) :
    ∃ J, PureControl P N s t W (pairEnergy E T x X) J := by
  obtain ⟨hv,hu⟩ := dual_transit ha E x ht
  have h₁ := hv.process (hx.segment t) ha (hs.trans hst)
  have h₂ := hu.process (hx.segment t) ha (hs.trans hst)
  exact ⟨_,(square_control h₁ hs hst hw).add (square_control h₂ hs hst hw) hw⟩

theorem four_squares (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) {W : Ω → ℝ} (hw : Weight ℱ P s W) :
    ∃ J, PureControl P N s t W (four E T x X Y) J := by
  obtain ⟨_,h⟩ := two_squares hx ha E x hs hst ht hw
  obtain ⟨_,g⟩ := two_squares hy ha E x hs hst ht hw
  exact ⟨_,h.add g hw⟩

def lifted (E : Geometric.Ground a) (T x ε : ℝ) (X : SPDE.Path Ω) (r : ℝ) (w : Ω) :=
  rayM E T x X r w + ε

theorem lifted_bright (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (T x : ℝ) (he : 0 < ε) :
    Bright P ℱ T (lifted E T x ε X) := by
  have hp (r) (hr : r ∈ Ico (0:ℝ) T) (w) : 0 < lifted E T x ε X r w :=
    add_pos_of_nonneg_of_pos (mixed_nn (ray_data ha E x hr.2).2 _ _) he
  have hi (r) (hr : r ∈ Ico (0:ℝ) T) : Integrable (rayM E T x X r) P :=
    mixed_integrable hx hr.1 (ray_data ha E x hr.2).1 (ray_data ha E x hr.2).2
  refine ⟨⟨fun r hr w => (hp r hr w).le,?_,fun r hr => (hi r hr).add (integrable_const ε),
    ?_⟩,hp⟩
  · intro r hr
    have hh := ray_data ha E x hr.2
    exact ((mixed_meas hh.1 hh.2).comp (hx.adapted _ hr.1)).add measurable_const
  intro s t hs hst ht W hw
  have h₁ := hi t ⟨hs.trans hst,ht⟩
  have h₂ := hi s ⟨hs,hst.trans_lt ht⟩
  have hh := hw.of_events h₁ h₂ (fun A hA => by
    rw [← setIntegral_condExp (ℱ.le s) h₁ hA]
    exact integral_congr_ae (ae_restrict_of_ae (ray_conditional hx ha E x hs hst ht)))
  simp only [lifted,mul_add]
  rw [integral_add (hw.prod_int h₁) (hw.int.mul_const ε),
    integral_add (hw.prod_int h₂) (hw.int.mul_const ε),hh]

end Details

end Manuscript

#print axioms Manuscript.Details.two_squares
#print axioms Manuscript.Details.four_squares
#print axioms Manuscript.Details.lifted_bright

