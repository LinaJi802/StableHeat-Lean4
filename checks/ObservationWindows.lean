import checks.ControlledObservation

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}

def baselinePath (D : ℝ → Ω → ℝ) (R : Ω × ℝ → ℝ) (q : Ω × ℝ) :=
  D 0 q.1 + accumulated 0 R q

def noisePart (D : ℝ → Ω → ℝ) (R : Ω × ℝ → ℝ) (t : ℝ) (w : Ω) :=
  D t w - baselinePath D R (w,t)

lemma bound_primitive {f : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntegrableOn f (Ioc 0 T))
    (hb : ∀ᵐ r ∂volume.restrict (Ioc 0 T), |f r| ≤ B) :
    (∫ r in Ioc 0 T, |f r|) ≤ B*T := by
  have he := integral_mono_ae hi.abs (integrable_const _) hb
  simpa only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal hT,sub_zero,smul_eq_mul,mul_comm] using he

variable [IsProbabilityMeasure Q]
variable (hD : Signal Q ℱ T D O R B)
include hD

lemma Signal.integrable : Integrable R (clock Q 0 T) :=
  .of_bound hD.cost.meas.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs] using hD.cap)

lemma Signal.paths :
    ∀ᵐ w ∂Q, IntegrableOn (fun r => R (w,r)) (Ioc 0 T) ∧
      ∀ᵐ r ∂volume.restrict (Ioc 0 T), |R (w,r)| ≤ B :=
  hD.integrable.prod_right_ae.and (Measure.ae_ae_of_ae_prod hD.cap)

lemma Signal.driver (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Driver Q ℱ s t D O R := by
  have h := Icc_subset_Icc hs ht
  exact ⟨hst,fun _ hr => hD.read _ (h hr),⟨1,zero_le_one,fun _ hr =>
    Eventually.of_forall fun w => by
      have hx := hD.unit _ (h hr) w
      rw [abs_of_nonneg hx.1]
      exact hx.2⟩,hD.past.meas,ae_mono (clock_sub _ hs ht) hD.version,hD.cost.meas,
    hD.integrable.mono_measure (clock_sub _ hs ht),fun _ hr _ ha =>
      hD.law _ _ (h hr).1 hr.2 ht _ ha⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.bound_primitive
#print axioms StableHeat.Growth.Dyadic.Signal.integrable
#print axioms StableHeat.Growth.Dyadic.Signal.paths
#print axioms StableHeat.Growth.Dyadic.Signal.driver

