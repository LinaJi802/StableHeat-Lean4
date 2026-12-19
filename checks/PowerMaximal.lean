import checks.DifferenceProcess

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
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable [IsProbabilityMeasure P]

def weakFactor (a : ℝ) := 1+4^a/(a-1)

lemma weakFactor_pos (ha : 1 < a) : 0 < weakFactor a := by
  have := sub_pos.mpr ha
  unfold weakFactor
  positivity

lemma self_control (P : Measure Ω) (a T) (H : SPDE.Density Ω) :
    Poisson.Controlled P a T (linearField H) H := ae_of_all _ fun _ _ => le_rfl

lemma power_root (ha : 0 < a) (hc : 0 ≤ c) (hC : 0 ≤ C) {b : ℝ≥0∞}
    (h : b ≤ ENNReal.ofReal (c^a*C)) : b.toReal^(1/a) ≤ c*C^(1/a) := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg (rpow_nonneg hc _) hC)] at he
  refine (rpow_le_rpow ENNReal.toReal_nonneg he (by positivity : 0 ≤ 1/a)).trans_eq ?_
  rw [mul_rpow (rpow_nonneg hc _) hC,← rpow_mul hc,mul_one_div_cancel ha.ne',rpow_one]

theorem peak_by_power (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hi : IntegralOn N D₁ T I) (hk : Known ℱ D₁)
    (hp : SPDE.Predictable ℱ H) (h : Poisson.Controlled P a T D₁ H)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hb : inputPower P a T H ≤ ENNReal.ofReal (c^a*C)) :
    Budget P (peak I T) (weakFactor a*c*C^(1/a)) := by
  obtain ⟨hi',he⟩ := hi.mean ha hT hp (hb.trans_lt ENNReal.ofReal_lt_top) hk h
  rw [mul_assoc]
  exact ⟨ae_of_all _ (peak_nonneg I T),hi',he.trans
    (mul_le_mul_of_nonneg_left (power_root (zero_lt_one.trans ha.1) hc hC hb)
      (weakFactor_pos ha.1).le)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.weakFactor_pos
#print axioms Manuscript.Mesh.self_control
#print axioms Manuscript.Mesh.power_root
#print axioms Manuscript.Mesh.peak_by_power

