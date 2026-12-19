import checks.UnweightedVariance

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
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}

def witnessBox : Set StableHeat.Mark := Ioc (1:ℝ) 2 ×ˢ Ioc (0:ℝ) 1 ×ˢ Ioi (1:ℝ)

lemma witness_measure (ha : a ∈ Ioo (1:ℝ) 2) :
    0 < (StableHeat.intensity a).real witnessBox := by
  have ht := Levy.tail ha zero_lt_one
  rw [setIntegral_const,smul_eq_mul,mul_one] at ht
  have hp : 0 < (nu a).real (Ioi 1) := by
    rw [ht]
    exact div_pos (mul_pos (Levy.c_pos ha) (Real.rpow_pos_of_pos zero_lt_one _)) (zero_lt_one.trans ha.1)
  simp only [measureReal_def, witnessBox,StableHeat.intensity,Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left
      (show Ioc (1:ℝ) 2 ⊆ Ioi 0 from fun _ ht => zero_lt_one.trans ht.1),
    Real.volume_Ioc]
  norm_num
  exact hp

lemma future_mark (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (he : MeasurableSet[ℱ 1] E) (hp : 0 < P.real E) :
    ¬ (∀ᵐ w ∂P, w ∈ E → ∀ p : StableHeat.Mark, p.1 ∈ Ioc (1:ℝ) 2 → N.N w {p} = 0) := by
  intro h
  have hb : MeasurableSet witnessBox :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioi)
  have hf : StableHeat.intensity a witnessBox < ∞ :=
    (ENNReal.toReal_pos_iff.mp (witness_measure ha)).2
  have hi : inside 1 2 witnessBox := fun _ hw => hw.1
  have hz := N.mean zero_le_one (by norm_num) (indicator_slab hb hf hi) E he
  rw [integral_indicator hb,setIntegral_const,smul_eq_mul,mul_one] at hz
  have hv : (fun w => raw N.N (witnessBox.indicator fun _ => 1) w) =ᵐ[P.restrict E]
      (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (ℱ.le 1 _ he),ae_restrict_of_ae h,
      ae_restrict_of_ae N.simple_marks] with w hw hn hs
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with p hm
    refine indicator_of_notMem (fun hq => ?_) _
    exact zero_ne_one ((hn hw p (hi p hq)).symm.trans hm.2.1)
  rw [integral_congr_ae hv,integral_zero] at hz
  exact (mul_pos hp (witness_measure ha)).ne hz

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.witness_measure
#print axioms Manuscript.Mesh.future_mark

