import checks.ZoomGain
import checks.RatioDisintegration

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

lemma observation_law (q : Share H m₀) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : Measurable[ℱ t] B) (hf : Measurable f) (hc : capital X Y t =ᵐ[P] f ∘ B) :
    (Q₀).map B = (P.map B).withDensity (fun i => ENNReal.ofReal (f i / m₀)) := by
  have hm := hb.mono (ℱ.le _) le_rfl
  ext E hE
  rw [Measure.map_apply hm hE,← trim_measurableSet_eq (ℱ.le t) (hb hE),q.past ht,
    trim_measurableSet_eq (ℱ.le t) (hb hE),bias,withDensity_apply _ (hm hE),
    withDensity_apply _ hE,setLIntegral_map hE (hf.div_const _).ennreal_ofReal hm]
  exact lintegral_congr_ae ((ae_restrict_of_ae hc).mono fun _ hw =>
    congrArg (fun x => ENNReal.ofReal (x/m₀)) hw)

end StableHeat.Restart

#print axioms StableHeat.Restart.observation_law

