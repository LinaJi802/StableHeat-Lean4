import checks.RecordIntegral
import StableHeat.Paper.Equation

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}

lemma Side.moutput (j : Side) (hf : Test f) (s t) : Measurable (output j.trace f s t) := by
  have hu := (hf.eval_lap_cont.measurable.comp j.trace_joint).stronglyMeasurable
  exact ((hf.eval_cont.measurable.comp (j.mtrace t)).sub
    (hf.eval_cont.measurable.comp (j.mtrace s))).sub (measurable_const.mul
      (hu.integral_prod_right' (ν := volume.restrict (Ioc s t))).measurable)

lemma Matches.residual (h : Matches P j Z X) (ht : 0 ≤ t) (f) :
    output j.trace f 0 t ∘ Z =ᵐ[P] output X f 0 t := by
  filter_upwards [h] with w hw
  simp only [comp_apply,output,hw.2,max_eq_left ht,max_self,drift]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [max_eq_left (le_of_lt hs.1)]

lemma source_eq {v' : Density Record} {w : Ω} {R : Record} (hv : Predictable history.rightCont v')
    (hu : Predictable ℱ u) (hf : Measurable f) (ht : t ≤ T) (a)
    (he : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s ≤ T → v' s R =ᵐ[volume] u s w) :
    source a v' f 0 t R =ᵐ[intensity a] source a u f 0 t w := by
  have hm := (field_known 0 t a hv hf).meas.comp (measurable_const (a := R) |>.prodMk measurable_id')
  have hn := (field_known 0 t a hu hf).meas.comp (measurable_const (a := w) |>.prodMk measurable_id')
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hn)).mpr ?_
  filter_upwards [he] with r hr
  by_cases h : r ∈ Ioc 0 t
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hr (h.2.trans ht))] with p hp
    change source a v' f 0 t R (r,p) = source a u f 0 t w (r,p)
    simp only [source,shape,panel,ite_eq_left h,hp]
  exact ae_of_all _ fun p => by
    change source a v' f 0 t R (r,p) = source a u f 0 t w (r,p)
    simp only [source,shape,ite_eq_right h]

lemma Matches.noise_term (h : Matches P j Z X) (H : Input P ℱ X u T)
    (hf : Test f) (ht : t ≤ T) (a) :
    ∀ᵐ w ∂P, source a j.field f 0 t (Z w) =ᵐ[intensity a] source a u f 0 t w :=
  (h.agrees H).mono fun _ he => source_eq j.field_pred H.predictable hf.meas ht a he

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.moutput
#print axioms StableHeat.Restart.Matches.residual
#print axioms StableHeat.Restart.Matches.noise_term

