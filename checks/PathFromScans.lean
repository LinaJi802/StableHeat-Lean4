import checks.ExactScan

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
variable {n k i j : ℕ} {E : Type*} [MeasurableSpace E] {V : E → State}
  {W : E → World} {L : E → ℝ × State} {σ : E → ℝ}

def scanState (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (t : ℝ) :=
  if 0 < t then
    let n := lookup a d F μ w t
    let z := cursor a d F μ w n
    if (entry a d F μ w n).1 = t then (cursor a d F μ w (n+1)).2
    else trimState (first a d z.2 (t-z.1))
  else μ

def scanDensity (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (t x : ℝ) :=
  let z := cursor a d F μ w (lookup a d F μ w t)
  (seed a d z.2 (t-z.1) x).toReal

lemma Run.state_eq (H : Run a d F μ ω) (ht : 0 ≤ t) :
    scanState a d F μ ω t = state a d μ t ω := by
  unfold scanState
  rcases ht.eq_or_lt with hh|hh
  · subst t
    rw [ite_eq_right (lt_irrefl _),state_zero]
  rw [ite_eq_left hh]
  dsimp only
  have hs := lookup_start a d F μ ω hh
  split
  · rename_i he
    have hi := hs.trans_eq he.symm
    have hm : clock a d F μ ω (lookup a d F μ ω t+1) = t :=
      (congrArg Prod.fst (cursor_next hi)).trans he
    rw [H.agrees,hm]
  · rename_i he
    rw [H.agrees,state_between H.ok H.ha H.hd (clock_nonneg _ _ _ _ _ _) hs.le (H.upto he)]

lemma Run.density_eq (H : Run a d F μ ω) (t x) :
    scanDensity a d F μ ω t x = density a d μ t ω x := by
  rcases lt_or_ge 0 t with h|h
  · exact H.gap_density h x
  have he : ∀ p : Mark, ¬(0 < p.1 ∧ p.1 < t) := fun p hp => h.not_gt (hp.1.trans hp.2)
  have hf : t - clock a d F μ ω (lookup a d F μ ω t) ≤ 0 :=
    sub_nonpos.mpr (h.trans (clock_nonneg _ _ _ _ _ _))
  change (seed _ _ _ (t - clock a d F μ ω (lookup a d F μ ω t)) x).toReal = _
  rw [density,H.ok.propagated H.ha (le_refl t)]
  simp [seed,carry,he,h.not_gt,hf.not_gt]

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Run.state_eq
#print axioms Manuscript.Details.FindMark.Run.density_eq

