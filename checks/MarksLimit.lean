import checks.ActualMarks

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
lemma mesh_pair (hw : IsCadlag (fun r => X (max r 0) w))
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x ε : ℝ)
    (hs : 0 ≤ s) (ht : t < T) (hr : r ∈ Ioc s t) :
    Tendsto (fun n => lifted E T x ε X (cell n s t r).1 w) atTop
        (𝓝 (rayPrior E T x X r w + ε)) ∧
    Tendsto (fun n => lifted E T x ε X (cell n s t r).2 w) atTop
        (𝓝 (lifted E T x ε X r w)) := by
  have hr₀ := hs.trans_lt hr.1
  have hr₁ := hr.2.trans_lt ht
  exact ⟨((ray_left ha E x hw ⟨hr₀,hr₁⟩).comp (cell_before hr)).add_const ε,
    ((ray_right ha E x hw ⟨hr₀.le,hr₁⟩).comp (edge_right hr ht.le)).add_const ε⟩

theorem marks_limit (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (he : 0 < ε) :
    AtPoints P N s t (costEdge (lifted E T x ε X) (lifted E T x ε Y))
      (markedD E T x ε X Y u v) := by
  have hT := ((hs.trans hst).trans ht.le)
  filter_upwards [actual_marks hx hy ha E x hT,hx.cadlag,hy.cadlag] with w hh h g p hp hn
  have hr := hp.2.trans_lt ht
  rw [hh p hr hn ε he.le,ray_cost ha E x he.le hr]
  have h₁ := mesh_pair h ha E x ε hs ht hp
  have h₂ := mesh_pair g ha E x ε hs ht hp
  have hd := (ray_data ha E x hr).2
  exact gap_limit (add_pos_of_nonneg_of_pos (mixed_nn hd _ _) he)
    (add_pos_of_nonneg_of_pos (mixed_nn hd _ _) he) h₁.1 h₂.1 h₁.2 h₂.2

theorem ray_balance (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s Z) (hn : ∀ w, 0 ≤ Z w) :
    Integrable (fun z => Z z.1 * markedD E T x ε X Y u v z) (roll P a s t) ∧
    bill P a s t Z (markedD E T x ε X Y u v) =
      priced P (lifted E T x ε X) (lifted E T x ε Y) Z s -
      priced P (lifted E T x ε X) (lifted E T x ε Y) Z t := by
  have hm := markedD_meas hx hy ha E T x ε
  have hd (z) : 0 ≤ markedD E T x ε X Y u v z := gap_nn _ _ _ _
  have hL := marks_limit hx hy ha E x hs hst ht he
  exact ⟨(marked_cost (lifted_bright hx ha E T x he) (lifted_bright hy ha E T x he)
    hs hst ht hw hn hm hd hL).1,marked_balance hx hy ha E x he hs hst ht hw hn hm hd hL⟩

end Details

end Manuscript

#print axioms Manuscript.Details.mesh_pair
#print axioms Manuscript.Details.marks_limit
#print axioms Manuscript.Details.ray_balance

