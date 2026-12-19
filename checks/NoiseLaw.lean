import checks.ProductOnPast
import checks.HorizonReciprocal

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

variable [IsProbabilityMeasure Q]

omit m [IsProbabilityMeasure Q] in
lemma noise_zero (D : ℝ → Ω → ℝ) (R : Ω × ℝ → ℝ) (w : Ω) :
    noisePart D R 0 w = 0 := by
  simp [noisePart,baselinePath,accumulated]

variable (hD : Signal Q ℱ T D O R B)
include hD

lemma Signal.noise_lp (hr : r ∈ Icc 0 T) : MemLp (noisePart D R r) 2 Q :=
  (unit_lp ((hD.read r hr).mono (ℱ.le _) le_rfl) (Eventually.of_forall (hD.unit _ hr))).sub
    (curve_square hD.continuous_part hr)

lemma Signal.noise_read (hr : r ∈ Icc 0 T) : Measurable[ℱ r] (noisePart D R r) :=
  (hD.read _ hr).sub (hD.continuous_part.read _ hr)

lemma Signal.noise_law (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (ha : MeasurableSet[ℱ s] A) :
    ∫ w in A, noisePart D R s w ∂Q = ∫ w in A, noisePart D R t w ∂Q := by
  have hk := hD.continuous_part.on hs hst ht
  have hd := hD.driver hs hst ht
  have he := (hD.law _ _ hs hst ht A ha).value
  have hf := (curve_balance hk hst A).value
  change (∫ w in A, D s w - sample (baselinePath D R) s w ∂Q) =
    (∫ w in A, D t w - sample (baselinePath D R) t w ∂Q)
  rw [integral_sub (hd.endpoint ⟨le_rfl,hst⟩).integrableOn (curve_int hk ⟨le_rfl,hst⟩).integrableOn,
    integral_sub (hd.endpoint ⟨hst,le_rfl⟩).integrableOn (curve_int hk ⟨hst,le_rfl⟩).integrableOn]
  linarith only [he,hf]

lemma Signal.noise_cond (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Q[noisePart D R t | ℱ s] =ᵐ[Q] noisePart D R s :=
  (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    ((hD.noise_lp ⟨hs.trans hst,ht⟩).integrable (by norm_num))
    (fun _ _ _ => ((hD.noise_lp ⟨hs,hst.trans ht⟩).integrable (by norm_num)).integrableOn)
    (fun _ hA _ => hD.noise_law hs hst ht hA)
    (hD.noise_read ⟨hs,hst.trans ht⟩).aestronglyMeasurable).symm

theorem Signal.martingale :
    Martingale (fun s : Icc (0:ℝ) T => noisePart D R s.val) (Horizon.during ℱ T) Q :=
  ⟨fun i => (hD.noise_read i.property).stronglyMeasurable,
    fun {i j} hij => hD.noise_cond i.property.1 hij j.property.2⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.noise_zero
#print axioms StableHeat.Growth.Dyadic.Signal.noise_lp
#print axioms StableHeat.Growth.Dyadic.Signal.noise_read
#print axioms StableHeat.Growth.Dyadic.Signal.noise_law
#print axioms StableHeat.Growth.Dyadic.Signal.noise_cond
#print axioms StableHeat.Growth.Dyadic.Signal.martingale

