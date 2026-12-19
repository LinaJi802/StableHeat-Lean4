import StableHeat.Bands.Site
import Mathlib.MeasureTheory.VectorMeasure.Integral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}

def signed (μ : State) := (μ : Measure ℝ).toSignedMeasure

def signedHeat (h x : ℝ) (ν : SignedMeasure ℝ) :=
  ∫ᵛ y, heatTest h x y ∂<•ν

lemma signed_self (μ : State) (h x) : signedHeat h x (signed μ) = M h x μ :=
  VectorMeasure.integral_toSignedMeasure

lemma signed_int (μ : State) (hh : 0 < h) (x) :
    (signed μ).Integrable (heatTest h x) := by
  rw [VectorMeasure.Integrable,signed,Measure.variation_toSignedMeasure]
  exact (heatTest_data hh x).toBB.integrable

lemma signed_pair (μ η : State) (hh : 0 < h) (x) :
    signedHeat h x (signed μ + signed η) = M h x μ + M h x η ∧
    signedHeat h x (signed μ - signed η) = M h x μ - M h x η := by
  have hu := signed_int μ hh x
  have hv := signed_int η hh x
  rw [← signed_self,← signed_self η]
  unfold signedHeat
  exact ⟨VectorMeasure.integral_add_vectorMeasure hu hv,
    VectorMeasure.integral_sub_vectorMeasure hu hv⟩

lemma av_heat (hf : Measurable f) (hh : 0 < h) (x) :
    av h x f = Heat.P h f x := by
  rw [Heat.P_density hf hh,av,SPDE.pair]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma density_pair (hf : Represents μ f) (hg : Represents η g)
    (hh : 0 < h) (x) :
    signedHeat h x (signed μ + signed η) = Heat.P h (f+g) x ∧
    signedHeat h x (signed μ - signed η) = Heat.P h (f-g) x := by
  have h₁ := hf.slice.integral (heatTest_data hh x).toBB
  have h₂ := hg.slice.integral (heatTest_data hh x).toBB
  rw [(signed_pair μ η hh x).1,(signed_pair μ η hh x).2,
    ← av_heat (hf.meas.add hg.meas) hh,← av_heat (hf.meas.sub hg.meas) hh]
  simp only [M,hf.eval,hg.eval,av,SPDE.pair,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,
    integral_add h₁ h₂,integral_sub h₁ h₂,and_self]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def heatDifference (X Y : SPDE.Path Ω) (s h x : ℝ) (w : Ω) :=
  heat X s h x w - heat Y s h x w

omit m in
lemma density_values (hx : Represents (X s w) (u s w)) (hy : Represents (Y s w) (v s w))
    (hh : 0 < h) (x) :
    amount X Y s h x w = Heat.P h (u s w + v s w) x ∧
    heatDifference X Y s h x w = Heat.P h (u s w - v s w) x := by
  obtain ⟨h₁,h₂⟩ := signed_pair (X s w) (Y s w) hh x
  exact ⟨h₁.symm.trans (density_pair hx hy hh x).1,h₂.symm.trans (density_pair hx hy hh x).2⟩

end Details

end Manuscript

#print axioms Manuscript.Details.signed_self
#print axioms Manuscript.Details.signed_pair
#print axioms Manuscript.Details.av_heat
#print axioms Manuscript.Details.density_pair
#print axioms Manuscript.Details.density_values

