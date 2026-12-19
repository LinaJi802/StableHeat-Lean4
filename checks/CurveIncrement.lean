import checks.BoundedCompensator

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

def sample (O : Ω × ℝ → ℝ) (r : ℝ) (w : Ω) := O (w,r)

lemma curve_int (hv : Multiplier Q ℱ s t O R) (hr : r ∈ Icc s t) :
    Integrable (sample O r) Q := by
  unfold sample
  simpa only [mul_one] using hv.pay_int hr (integrable_const (1:ℝ))

lemma curve_balance (hv : Multiplier Q ℱ s t O R) (hst : s ≤ t) (A : Set Ω) :
    Balance (Q.restrict A) s t (sample O) R := by
  obtain ⟨C,hC⟩ := hv.variation
  have hi := hC.int.mono_measure (Dynkin.clock_le (Measure.restrict_le_self (s := A)))
  have ht := curve_int hv ⟨hst,le_rfl⟩
  have hs := curve_int hv ⟨le_rfl,hst⟩
  refine ⟨hi,?_⟩
  unfold clock
  rw [integral_prod _ hi,← integral_sub ht.integrableOn hs.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hv.evolve] with w hw
  exact hw.integral hst

omit [IsProbabilityMeasure Q] in
lemma product_int (hv : Multiplier Q ℱ s t O R) (hr : r ∈ Icc s t)
    (hi : Integrable (D r) Q) : Integrable (payout O D r) Q :=
  hv.pay_int hr hi

lemma curve_square (hv : Multiplier Q ℱ s t O R) (hr : r ∈ Icc s t) :
    MemLp (sample O r) 2 Q := by
  obtain ⟨C,_,hC⟩ := hv.bound
  exact bounded_lp ((hv.read _ hr).mono (ℱ.le _) le_rfl) (hC.mono fun _ h => h r hr)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.curve_int
#print axioms StableHeat.Growth.Dyadic.curve_balance
#print axioms StableHeat.Growth.Dyadic.product_int
#print axioms StableHeat.Growth.Dyadic.curve_square

