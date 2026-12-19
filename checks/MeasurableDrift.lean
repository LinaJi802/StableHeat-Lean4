import checks.NormalizedDrift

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


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

def driftRate (a T : ℝ) (F : Surface) (u v : Density Ω) (q : Ω × ℝ) :=
  localDrift a (F (T-q.2)) (u q.2 q.1) (v q.2 q.1)

lemma local_meas {ι : Type*} [MeasurableSpace ι] {U V G : ι → ℝ → ℝ}
    (hu : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry V))
    (hg : Measurable (Function.uncurry G)) (a : ℝ) :
    Measurable (fun i => localDrift a (G i) (U i) (V i)) := by
  have hm : Measurable (fun i => ownTerm a (G i) (V i)) :=
    mPair (F := fun i => Growth.source a (G i)) (hg.pow_const a) hv
  have hi : Measurable (fun i => ∫ x, interaction a (G i) (U i) (V i) x) :=
    Heat.param_integral (((hg.pow_const (a-1)).mul
      ((hu.pow_const (1/a)).sub (hv.pow_const (1/a)))).mul (hv.pow_const (1-1/a)))
  have hx : Measurable (fun i => total (U i)) := Heat.param_integral hu
  have hy : Measurable (fun i => total (V i)) := Heat.param_integral hv
  exact (mPair hg hv).neg.exp.mul (hm.sub ((measurable_const.div (hx.sub hy)).mul hi))

omit [IsProbabilityMeasure P] in
lemma drift_pred (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero) (T) :
    Past ℱ (driftRate a T F u v) := by
  have hp := past_time ℱ
  have hu := H.high.predictable
  have hv := H.low.predictable
  let _ := pred ℱ
  have hm : Measurable (Function.uncurry (fun w : ℝ × Ω => F (T-w.1))) :=
    hF.base.meas.comp ((measurable_const.sub (hp.comp measurable_fst)).prodMk measurable_snd)
  exact local_meas (U := fun w : ℝ × Ω => u w.1 w.2)
    (V := fun w : ℝ × Ω => v w.1 w.2) (G := fun w : ℝ × Ω => F (T-w.1)) hu hv hm a

omit [IsProbabilityMeasure P] in
lemma reading_meas (H : Twin N μ η X Y u v) (hF : Flow F Ito.zero) (T) (hr : 0 ≤ r) :
    Measurable[ℱ r] (reading Y T F r) :=
  ((eval_meas_nn (hF.base.bb (T-r)).meas (hF.nn _)).comp (H.low.adapted r hr)).neg.exp

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.local_meas
#print axioms StableHeat.Growth.Dyadic.drift_pred
#print axioms StableHeat.Growth.Dyadic.reading_meas

