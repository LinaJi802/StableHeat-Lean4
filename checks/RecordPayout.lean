import checks.EndOfRecord

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

def logFromRecord (b : ℝ) (r : Record) : ℝ :=
  capped b (mass (r.1 0)-mass (r.2.1 0)) (mass (r.1 1)-mass (r.2.1 1))

lemma read_log (b : ℝ) : Measurable (logFromRecord b) := by
  have hm (i : ℚ) : Measurable (fun r : Record => mass (r.1 i)-mass (r.2.1 i)) :=
    (Twin.mass_meas.comp ((measurable_pi_apply i).comp measurable_fst)).sub
      (Twin.mass_meas.comp ((measurable_pi_apply i).comp measurable_snd.fst))
  exact (capped_meas b).comp ((hm 0).prodMk (hm 1))

namespace Zoom
variable (D : Zoom a)
omit [IsProbabilityMeasure P] in
lemma fragment_log (N : Noise a P ℱ) (X Y : Path Ω) (b : ℝ) :
    logFromRecord b ∘ D.fragment N X Y = gainStep X Y b D.S (D.S+D.h) := by
  funext w
  simp only [fragment,logFromRecord,comp_apply,past,cutSheet,encode,recordState,
    Rat.cast_one,Rat.cast_zero,le_refl,zero_le_one,ite_true,max_eq_left zero_le_one,max_self]
  change capped b (capital (D.path X) (D.path Y) 0 w)
    (capital (D.path X) (D.path Y) 1 w) = _
  rw [D.capital_eq,D.capital_eq,D.clock_zero,D.clock_one,gainStep,capped,capped,
    mul_div_mul_left _ _ D.weight_pos.ne']
end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.read_log
#print axioms StableHeat.Restart.Zoom.fragment_log

