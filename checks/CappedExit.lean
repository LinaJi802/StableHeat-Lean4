import checks.RationalExit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}

/-- σₙ with S = T′ − ε. -/
def capTime (X Y : SPDE.Path Ω) (S : ℝ) (n : ℕ) (w : Ω) :=
  (min (S : WithTop ℝ) (massTime X Y n w)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))

lemma cap_coe (X Y : SPDE.Path Ω) (S : ℝ) (n : ℕ) (w : Ω) :
    (capTime X Y S n w : WithTop ℝ) = min (S : WithTop ℝ) (massTime X Y n w) :=
  WithTop.coe_untop _ _

lemma cap_range (hT : 0 ≤ T) (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) :
    capTime X Y T n w ∈ Icc 0 T := by
  have hp : ((0:ℝ) : WithTop ℝ) ≤ massTime X Y n w := by
    apply inf_lower
    rintro _ ⟨q,rfl,hq,_⟩
    exact WithTop.coe_le_coe.mpr hq
  constructor <;> rw [← WithTop.coe_le_coe,cap_coe]
  · exact le_min (WithTop.coe_le_coe.mpr hT) hp
  exact min_le_left _ _

theorem cap_exact (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (T ε : ℝ) (n : ℕ) :
    (capTime X Y (T-ε) n w : WithTop ℝ) =
      min ((T-ε : ℝ) : WithTop ℝ) (sInf (exceed X Y n w)) := by
  rw [cap_coe,exit_exact hx hy]; rfl

lemma cap_mono (X Y : SPDE.Path Ω) (T : ℝ) (w : Ω) :
    Monotone (fun n => capTime X Y T n w) := by
  intro n m h
  rw [← WithTop.coe_le_coe,cap_coe,cap_coe]
  exact min_le_min le_rfl (exit_mono X Y w h)

lemma cap_eventually (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w)) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, capTime X Y T n w = T := by
  filter_upwards [exit_diverges hx hy T] with n hn
  exact WithTop.coe_eq_coe.mp ((cap_coe X Y T n w).trans (min_eq_left hn.le))

variable [m : MeasurableSpace Ω] {P : Measure Ω}
  {a : ℝ} {μ η : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω}

theorem cap_stopping (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (hT : 0 ≤ T) (n : ℕ) : Cutoff ℱ T (capTime X Y T n) := by
  refine ⟨hT,cap_range hT X Y n,?_⟩
  simp only [cap_coe]
  exact (isStoppingTime_const ℱ T).min (mass_stopping hx hy n)

theorem ae_mass_exit (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v) :
    ∀ᵐ w ∂P, (∀ n, massTime X Y n w = massExit X Y n w) ∧
      (∀ T : ℝ, ∀ᶠ n : ℕ in atTop, (T : WithTop ℝ) < massTime X Y n w) ∧
      (∀ T : ℝ, ∀ᶠ n : ℕ in atTop, capTime X Y T n w = T) := by
  filter_upwards [hx.cadlag,hy.cadlag] with w h k
  exact ⟨exit_exact h k,exit_diverges h k,cap_eventually h k⟩

end Details

end Manuscript

#print axioms Manuscript.Details.cap_exact
#print axioms Manuscript.Details.cap_mono
#print axioms Manuscript.Details.cap_eventually
#print axioms Manuscript.Details.cap_stopping
#print axioms Manuscript.Details.ae_mass_exit

