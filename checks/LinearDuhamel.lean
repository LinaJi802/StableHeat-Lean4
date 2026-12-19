import checks.PointCoefficient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

def source (a L : ℝ) := linearSource a (base a L)

structure Evolution (a L : ℝ) (f : ℝ → ℝ) (u : SpaceTime) : Prop where
  meas : Measurable (uncurry u)
  nn : ∀ t x, 0 ≤ u t x
  bound : ∀ t x, u t x ≤ P t f x
  formula : ∀ t, u t = fun x => P t f x - J (source a L u) t x

lemma extend_clock {F : SpaceTime} (hf : Data f) (hu : Within (datum f) u)
    (he : Evolves (datum f) (fun t x => -(F t x * u t x)) u) :
    let v := fun t => if 0 < t then u t else f
    Measurable (uncurry v) ∧ (∀ t x, 0 ≤ v t x) ∧ (∀ t x, v t x ≤ P t f x) ∧
    ∀ t, v t = fun x => P t f x - J (fun t x => F t x * v t x) t x := by
  intro v
  refine ⟨?_,?_,?_,?_⟩
  · have h : Measurable (fun z : ℝ × ℝ => if 0 < z.1 then u z.1 z.2 else f z.2) :=
      hu.meas.ite (measurableSet_lt measurable_const measurable_fst) (hf.meas.comp measurable_snd)
    convert h using 1
    ext z
    simp [uncurry,v,ite_apply]
  · intro t x
    unfold v
    split
    · exact hu.nn t ‹_› x
    exact hf.nn x
  · intro t x
    unfold v
    split
    · exact hu.le t ‹_› x
    rw [P_nonpos (le_of_not_gt ‹_›)]
  intro t
  ext x
  rcases lt_or_ge 0 t with ht|ht
  · rw [show v t = u t from ite_eq_left ht,he t ht x,datum,sub_eq_add_neg,J,J,← integral_neg]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [v,ite_eq_left hs.1,back,P,integral_neg]
  simp [v,not_lt.mpr ht,P_nonpos ht,J]

theorem Setup.evolve (S : Setup a L) (hf : Data f) :
    ∃ u, Evolution a L f u := by
  obtain ⟨c,hc⟩ := S.clip hf
  obtain ⟨hm,hn,hb,he⟩ := extend_clock hf hc.limit_within hc.solution
  exact ⟨_,hm,hn,hb,he⟩

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.source
#print axioms Manuscript.LinearEstimate.Evolution
#print axioms Manuscript.LinearEstimate.extend_clock
#print axioms Manuscript.LinearEstimate.Setup.evolve

