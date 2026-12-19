import checks.ExactNoiseError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}

def Represents (P : Measure Ω) (u : SPDE.Density Ω) (F : Ω → Lone T) : Prop :=
  ∀ᵐ w ∂P, Joint.panel u w =ᵐ[strip T] F w

lemma packed_represents (hf : ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip T)) :
    Represents P u (fun w => pack T (Joint.panel u w)) :=
  hf.mono fun _ h => (pack_coe h).symm

lemma history_represents (P : Measure Ω) (F : Ω → Lone T) (l : ℕ) :
    Represents P (historyAverage l F) (fun w => delayed l (F w)) :=
  ae_of_all _ (historyAverage_ae l F)

lemma power_on_strip (P : Measure Ω) (T a) (hp : SPDE.Predictable ℱ H) :
    inputPower P a T H =
    ∫⁻ w, ∫⁻ z, ENNReal.ofReal (|Joint.panel H w z| ^ a) ∂strip T ∂P := by
  refine lintegral_congr fun w => Eq.symm ?_
  have hm : Measurable (Joint.panel H w) := (Joint.mpanel hp).of_uncurry_left
  exact lintegral_prod _ (((continuous_abs.measurable.comp hm).pow_const a).ennreal_ofReal.aemeasurable)

lemma power_by_budget (hp : SPDE.Predictable ℱ H) (hc : 0 ≤ c)
    (hi : Budget P Y C)
    (hb : ∀ᵐ w ∂P, (∫⁻ z, ENNReal.ofReal (|Joint.panel H w z| ^ a) ∂strip T)
      ≤ ENNReal.ofReal (c * Y w)) :
    inputPower P a T H ≤ ENNReal.ofReal (c*C) := by
  rw [power_on_strip _ _ _ hp]
  refine (lintegral_mono_ae hb).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.int.const_mul _)
    (hi.nn.mono fun _ h => mul_nonneg hc h),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.le hc)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packed_represents
#print axioms Manuscript.Mesh.history_represents
#print axioms Manuscript.Mesh.power_on_strip
#print axioms Manuscript.Mesh.power_by_budget

