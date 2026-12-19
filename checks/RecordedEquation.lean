import checks.RecordResidual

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

structure Evolution (N : Noise a P ℱ) (X : Path Ω) (u : Density Ω) (T : ℝ) : Prop
    extends Input P ℱ X u T where
  equation : ∀ f, Test f → FromZeroTo N X u f T

def Side.Fixed (j : Side) (a : ℝ) (Q : Measure Record) (f : ℝ → ℝ) (t : ℝ) :=
  RecordLimit a 0 t Q (source a j.field f 0 t) (output j.trace f 0 t)

lemma Side.Fixed.realize [IsProbabilityMeasure Q] (h : j.Fixed a Q f t) (hl : Law a Q) :
    LocalIntegral hl.noise 0 t (source a (j.liquid Q) f 0 t) (output (j.live Q) f 0 t) :=
  RecordLimit.lift h hl

variable [IsProbabilityMeasure P]

theorem Evolution.fixed (H : Evolution N X u T) (h : Matches P j Z X) (hz : Measurable Z)
    (hp : Respects ℱ Z) (hn : marks ∘ Z =ᵐ[P] N.N) (hf : Test f) (ht : 0 ≤ t) (hu : t ≤ T) :
    j.Fixed a (P.map Z) f t := by
  refine record_integral (H.equation f hf t ht hu) le_rfl ht hz hp hn
    (field_known _ _ _ j.field_pred hf.meas) ?_ (h.noise_term H.toInput hf hu a)
    (j.moutput hf 0 t) (h.residual ht f)
  exact fun _ _ h' => ite_eq_right h'

theorem evolution_of_segment (H : Segment N μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) :
    Evolution N X u T := by
  have hp : ProcessOn P ℱ μ X u T :=
    ⟨H.adapted,H.cadlag,H.initial,H.nonneg,H.predictable,H.represents⟩
  refine ⟨⟨H.adapted,H.cadlag,H.nonneg,H.predictable,H.represents⟩,?_⟩
  obtain ⟨τ,hτ,he⟩ := H.equation
  intro f hf t ht hu
  have hh n := (he n f hf 0 le_rfl t ht hu).localIntegral
    (stopped_known 0 t a H.predictable hf.meas (hτ.stopping n)).meas
  refine LocalIntegral.closed ht hh (hp.finite ha le_rfl hu hf) ?_ ?_
  · filter_upwards [hτ.exhaust] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
    change t ≤ τ n w at hn
    simp only [charge,integrand,min_eq_left hn,min_eq_left (ht.trans hn),source,shape,
      panel,Dynkin.root,sub_self,toll,abs_zero,κ_zero,integral_zero]
  filter_upwards [hτ.exhaust] with w hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
  change t ≤ τ n w at hn
  simp only [innovation,min_eq_left hn,min_eq_left (ht.trans hn),output]

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.Fixed.realize
#print axioms StableHeat.Restart.Evolution.fixed
#print axioms StableHeat.Restart.evolution_of_segment

