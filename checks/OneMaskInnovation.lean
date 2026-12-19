import checks.PairExitTime
import StableHeat.Strong.Drift
import StableHeat.HalfLine.Noise

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

def primitive (a d : ℝ) (μ : State) (f : ℝ → ℝ) (t : ℝ) (w : World) :=
  drift (state a d μ) f w 0 t

def innovationAt (a d : ℝ) (μ : State) (f : ℝ → ℝ) (t : ℝ) :=
  Joint.output (state a d μ) f 0 t

lemma lap_test (hf : Mask f L) : BB (lap f) :=
  ⟨hf.reg.lap_cont.measurable,L,hf.curvature⟩

lemma primitive_read (a d μ t) (hf : Mask f L) :
    Measurable[flow a t] (primitive a d μ f t) := by
  have hm : Measurable (fun p : World × ℝ => SPDE.eval (state a d μ p.2 p.1) (lap f)) :=
    (eval_meas (lap_test hf)).comp (mstate a d μ measurable_snd measurable_fst)
  have hu : Measurable (primitive a d μ f t) :=
    measurable_const.mul (hm.stronglyMeasurable.integral_prod_right'.measurable)
  intro B hB
  refine ⟨hu hB,fun w p hp => ?_⟩
  have he : primitive a d μ f t (mark a w p) = primitive a d μ f t w := by
    unfold primitive drift
    refine congrArg ((1/2:ℝ) * ·) ?_
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro r hr
    exact congrArg (fun u => SPDE.eval u (lap f)) (Cut.state_before a d μ r w p (hr.2.trans_lt hp))
  exact Iff.of_eq (congrArg (· ∈ B) he)

lemma innovation_read (a d μ) (ht : 0 ≤ t) (hf : Mask f L) :
    Measurable[flow a t] (innovationAt a d μ f t) :=
  (((eval_meas hf.reg.bb).comp (Cut.adapted a d μ t)).sub
    (((eval_meas hf.reg.bb).comp (Cut.adapted a d μ 0)).mono ((flow a).mono ht) le_rfl)).sub
      (primitive_read _ _ _ _ hf)

lemma innovation_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hf : Mask f L) :
    Integrable (innovationAt a d μ f t) (base a) :=
  (Joint.single_aware ha hd μ le_rfl ht hf.reg.bb).centered_int.congr
    ((Cut.weak ha hd μ le_rfl ht hf.reg).mono fun _ hw => hw.symm)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.lap_test
#print axioms StableHeat.Cut.Concentration.primitive_read
#print axioms StableHeat.Cut.Concentration.innovation_read
#print axioms StableHeat.Cut.Concentration.innovation_int

