import checks.AbsorptionSecant
import StableHeat.Heat.Ode

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

variable {Q R u v : SpaceTime}

def linearLoss (a : ℝ) (u v : SpaceTime) (r y : ℝ) :=
  -(diffRate a (u r y) (v r y) * (u r y - v r y))

lemma linearLoss_eq (a u v r y) :
    reaction a u r y - reaction a v r y = linearLoss a u v r y := by
  rw [linearLoss,diffRate_mul,reaction,reaction]
  ring

/-- The complete mild identity from time zero for the signed difference. -/
theorem difference_mild (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R)
    (hu : Heat.Mild a Q u) (hv : Heat.Mild a R v) :
    Evolves (fun t x => Q t x - R t x) (linearLoss a u v) (fun t x => u t x - v t x) := by
  obtain ⟨b,H,L⟩ := common_cap ha hQ hR
  have h₁ := H.negative hu.within
  have h₂ := L.negative hv.within
  intro t ht x
  dsimp only
  rw [hu.eqn t ht x,hv.eqn t ht x,add_sub_add_comm,J,J,J,← integral_sub
    (h₁.back_integrable hQ (k_rate H.pos) ht x)
    (h₂.back_integrable hR (k_rate L.pos) ht x)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [back]
  rw [← P_sub (h₁.bb hQ hr.1) (h₂.bb hR hr.1)]
  exact congrArg (fun g => Heat.P (t-r) g x) (funext (linearLoss_eq a u v r))

theorem difference_trajectory (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R)
    (hu : Heat.Mild a Q u) (hv : Heat.Mild a R v) :
    Trajectory (fun r y => u r y - v r y) (linearLoss a u v) :=
  ((hu.trajectory ha hQ).sub (hv.trajectory ha hR)).replace
    (fun r _ y => linearLoss_eq a u v r y)

end Details

end Manuscript

#print axioms Manuscript.Details.linearLoss_eq
#print axioms Manuscript.Details.difference_mild
#print axioms Manuscript.Details.difference_trajectory

