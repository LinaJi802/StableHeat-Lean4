import checks.UnweightedCost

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

theorem bare_energy (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    (∫ q, squareField (segmentField (bare R d μ) 0 T) q ∂P.prod (StableHeat.intensity a)) =
    Cut.err a d * T * SPDE.mass μ := by
  have hm := bare_known R d μ
  have hk : Measurable (squareField (segmentField (bare R d μ) 0 T)) :=
    (hm.segment 0 T).meas.pow_const 2
  have hp : Measurable (fun p : Ω × ℝ × ℝ => Joint.panel (R.field d μ) p.1 p.2) :=
    Joint.mpanel (R.field_pred d μ)
  have he : (∫⁻ q, ENNReal.ofReal (squareField (segmentField (bare R d μ) 0 T) q)
      ∂P.prod (StableHeat.intensity a)) =
      ENNReal.ofReal (Cut.err a d) * flowPower P T (R.field d μ) := by
    rw [← field_occupation P T (R.field_pred d μ),
      lintegral_prod _ hk.ennreal_ofReal.aemeasurable,
      lintegral_prod _ hp.ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    change (∫⁻ p, ENNReal.ofReal (segmentField (bare R d μ) 0 T w p ^ 2)
      ∂StableHeat.intensity a) = _
    rw [markSquare_strip a T hm w,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have hn : 0 ≤ Joint.panel (R.field d μ) w z := (R.regular ha hd μ).nonneg _ _ _
    rw [bare,missing_exact ha hd _ _ hn,one_pow,one_mul,mul_comm,
      ENNReal.ofReal_mul (Cut.err_pos ha hd).le]
  rw [integral_eq_lintegral_of_nonneg_ae (f := squareField (segmentField (bare R d μ) 0 T)) (ae_of_all _ fun _ => sq_nonneg _) hk.aestronglyMeasurable,
    he,field_power R ha hd,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Cut.err_pos ha hd).le, ENNReal.toReal_ofReal (mass_nn _),
    ENNReal.toReal_ofReal hT]
  ring

omit [IsProbabilityMeasure P] in
lemma initial_interval (hi : IntegralOn N D₁ T I) (ht : t ≤ T) : IntegralOn N D₁ t I :=
  ⟨hi.cadlag, fun r hr => hi.fixed r ⟨hr.1,hr.2.trans ht⟩⟩

theorem bare_variance (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (ht : t ∈ Icc 0 T) :
    MemLp (I t) 2 P ∧ (∫ w, I t w ^ 2 ∂P) = Cut.err a d * t * SPDE.mass μ := by
  have he := integral_on_isometry (initial_interval hi ht.2) ht.1 (bare_known R d μ)
    (bare_square R ha hd μ ht.1)
  exact ⟨he.1, he.2.trans (bare_energy R ha hd μ ht.1)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_energy
#print axioms Manuscript.Mesh.initial_interval
#print axioms Manuscript.Mesh.bare_variance

