import checks.SharpQuotient
import StableHeat.Linear

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a c d s : ℝ} {u : SpaceTime}

def recenter (e : ClassicalHeat s u) (y : ℝ) :
    ClassicalHeat s (fun t x => u t (x+y)) where
  X t x := e.X t (x+y)
  XX t x := e.XX t (x+y)
  T t x := e.T t (x+y)
  cont := e.cont.comp (f := fun p : ℝ × ℝ => (p.1,p.2+y))
    (by fun_prop) (fun _ hp => ⟨hp.1,mem_univ _⟩)
  dx r h x := by simpa only [mul_one, Function.comp_def] using! (e.dx r h (x+y)).comp x ((hasDerivAt_id' x).add_const y)
  dxx r h x := by simpa only [mul_one, Function.comp_def] using! (e.dxx r h (x+y)).comp x ((hasDerivAt_id' x).add_const y)
  dt r h x := e.dt r h (x+y)

theorem linear_at (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : 0 < d) :
    ∃ M > 0, ∀ s > 0, ∀ η ≥ 0, ∀ H : ℝ, H = s+η → ∀ L : ℝ, c ≤ L * H^γ a →
    ∀ D y : ℝ, ∀ u : SpaceTime, ∀ e : ClassicalHeat s u,
    (∀ r ≥ s, ∀ x, 0 ≤ u r x) → UpperOnStrips s u →
    (∀ r > s, ∀ x, e.residual r x ≤ -(a*pointV a L (r+η) (x-y)^(a-1)*u r x)) →
    (∀ x, u s x ≤ D*H^(-p a)*exp (-((x-y)^2)/(d*H))) →
    ∀ t ≥ s, ∀ x, |u t x| ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-Lambda a-1/2) := by
  obtain ⟨M,hM,h⟩ := StableHeat.linear ha hc hd
  refine ⟨M,hM,?_⟩
  intro s hs η hη H hH L hL D y u e hn hb hr hi t ht x
  have hk : UpperOnStrips s (fun r z => u r (z+y)) := by
    intro T hT
    obtain ⟨B,hB⟩ := hb T hT
    exact ⟨B,fun r h' z => hB r h' (z+y)⟩
  have h₁ (r) (h' : s < r) (z : ℝ) : (recenter e y).residual r z ≤
      -(a*pointV a L (r+η) z^(a-1)*u r (z+y)) := by
    simpa only [add_sub_cancel_right] using! hr r h' (z+y)
  have h₂ (z : ℝ) : u s (z+y) ≤ D*H^(-p a)*exp (-(z^2)/(d*H)) := by
    simpa only [add_sub_cancel_right] using hi (z+y)
  simpa only [sub_add_cancel] using h s hs η hη H hH L hL D _ (recenter e y)
    (fun r h' z => hn r h' (z+y)) hk h₁ h₂ t ht (x-y)

end Details

end Manuscript

#print axioms Manuscript.Details.linear_at

