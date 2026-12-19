import checks.MaskedPair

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

theorem pure_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s Z) (n : ℕ) :
    ∃ K ≥ 0, ∀ᶠ k : ℕ in atTop, WithinBudget P N s t Z
      (lifted E T x ε X) (lifted E T x ε Y) (safe X Y n) K k := by
  obtain ⟨B,hB,hb⟩ := safe_test hx hy ha E x ht n
  obtain ⟨J,hJ⟩ := four_squares hx hy ha E x hs hst ht hw
  refine ⟨2*slopeCap ε (B+ε),by unfold slopeCap; positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(B+ε)))]
    with k hk
  refine ⟨?_,_,_,hJ.scale (cap_nonneg he hB k),?_⟩
  · intro l hl
    have hl' := hl.2.trans_lt ht
    filter_upwards [hb l ⟨hs.trans hl.1,hl.2⟩] with w h₁ hw'
    have h₂ (Q : SPDE.Path Ω) (hq : tested E T x Q l w ≤ B) :
        lifted E T x ε Q l w ≤ B+ε := (lifted_bounds ha hl' ε).2.trans (by gcongr)
    unfold total
    linarith only [h₂ X (h₁ hw').1,h₂ Y (h₁ hw').2,hk]
  intro l r hl hlr hr
  filter_upwards [hb l ⟨hs.trans hl,hlr.trans hr⟩] with w h₁ hw'
  exact edge_estimate ha ((hlr.trans hr).trans_lt ht) (hr.trans_lt ht) he (h₁ hw').1
    (h₁ hw').2 hk

theorem marked_balance (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s Z) (hn : ∀ w, 0 ≤ Z w)
    {D : Fee Ω} (hm : MarkReal ℱ D) (hd : ∀ z, 0 ≤ D z)
    (hL : AtPoints P N s t (costEdge (lifted E T x ε X) (lifted E T x ε Y)) D) :
    bill P a s t Z D =
      priced P (lifted E T x ε X) (lifted E T x ε Y) Z s -
      priced P (lifted E T x ε X) (lifted E T x ε Y) Z t :=
  accounted_loss (lifted_bright hx ha E T x he) (lifted_bright hy ha E T x he)
    hs hst ht hw hn hm hd hL (safe_anti X Y) (safe_meas hx hy)
    (fun r => (ae_mass_exit hx hy).mono fun _ h => h.2.1 r)
    (pure_bound hx hy ha E x he hs hst ht hw)

end Details

end Manuscript

#print axioms Manuscript.Details.pure_bound
#print axioms Manuscript.Details.marked_balance

