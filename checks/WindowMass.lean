import checks.LeakViaFraction
import checks.LowerLiminf
import checks.ChargedMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q Q' : Windows Ω}
  {u M B K : ℝ}

theorem cutoff_formula (a b u L t : ℝ) (j : ℝ → ℝ) :
    chi (price a b) (u-L) j t =
      max 0 (1-((log b)^((1+p a*(8/9))/2))⁻¹ * (∫ v in Ioc (u-L) t, 1+j v)) := by
  rw [chi,room,debit,price,exponent,inv_mul_eq_div]
  rfl

theorem window_mass [IsProbabilityMeasure P] (l L) :
    bracketMean P (fun _ _ => 1) l L = (days l L).real univ/l := by
  rw [bracketMean]
  simp [integral_const]

theorem window_half (P : Measure Ω) [IsProbabilityMeasure P] (L) :
    Tendsto (fun l => bracketMean P (fun _ _ => 1) l L) atTop (𝓝 (1/2)) := by
  simp_rw [window_mass]
  exact time_fraction L

open scoped Classical in
def Windows.admitted (Q : Windows Ω) (L M : ℝ) (w : Ω) (u : ℝ) : ℝ :=
  if gate L (Q.T w) M (Q.Y w) (Q.logPi w) u then 1 else 0

omit [MeasurableSpace Ω] in
lemma Windows.admitted_range (Q : Windows Ω) (L M : ℝ) (w : Ω) (u) :
    Q.admitted L M w u ∈ Icc 0 1 := by
  unfold admitted
  split <;> norm_num

lemma Windows.Borel.admitted_meas (H : Q.Borel) (L M) :
    Measurable (Function.uncurry (Q.admitted L M)) :=
  Measurable.ite (H.gate_meas L M) measurable_const measurable_const

omit [MeasurableSpace Ω] in
lemma Windows.Same.admitted {w : Ω} {S : ℝ} (H : Windows.Same Q Q' w S)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hS : l-1 ≤ S) (hu : u ∈ Ioo (l/2+L) (l-1)) (M) :
    Q'.admitted L M w u = Q.admitted L M w u := by
  have ht : u-L ∈ Icc 0 S := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simp only [Windows.admitted,gate,H.time,H.old ht,H.log ht]
  exact same_if

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cutoff_formula
#print axioms StableHeat.Growth.Sampling.window_mass
#print axioms StableHeat.Growth.Sampling.window_half
#print axioms StableHeat.Growth.Sampling.Windows.admitted_range
#print axioms StableHeat.Growth.Sampling.Windows.Borel.admitted_meas
#print axioms StableHeat.Growth.Sampling.Windows.Same.admitted

