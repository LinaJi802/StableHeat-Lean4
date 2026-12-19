import checks.PredictableInterval

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

theorem from_action (hf : Aware a F) (hk : Poisson.Known (flow a) F)
    (hs : ∀ w p, p.1 ∉ Ioc (0:ℝ) 1 → F w p = 0)
    (hb : Budget (coins a) (fun q => Poisson.toll (F q.1 q.2)) B)
    (hA : MeasurableSet A) :
    (∫ w in A, |centered a F w| ∂base a) ≤ 2*(base a).real A + 2*B := by
  have hc := hf.stochastic hk le_rfl zero_le_one hs (b := False) (fun h => h.elim)
  let E := Cloud.project a ⁻¹' A
  have he := hc.event_bound E
  have hp := preserve a
  have hm := continuous_abs.measurable.comp hf.centered_meas
  have hv : (∫ w in E, |centered a F (Cloud.project a w)| ∂(base a).completion) =
      ∫ w in A, |centered a F w| ∂base a := by
    have hw := setIntegral_map (μ := (base a).completion) (f := fun w => |centered a F w|)
      hA hm.aestronglyMeasurable hp.measurable.aemeasurable
    rw [hp.map_eq] at hw
    exact hw.symm
  have hE : (base a).completion.real E = (base a).real A := by
    rw [measureReal_def,measureReal_def]
    exact congrArg ENNReal.toReal (hp.measure_preimage hA.nullMeasurableSet)
  have hm' : Measurable (fun w => Poisson.action (intensity a) (F w)) :=
    (Poisson.toll_cont.measurable.comp hf.meas).stronglyMeasurable.integral_prod_right'.measurable
  have hi := integral_map (μ := (base a).completion) (f := fun w => Poisson.action (intensity a) (F w))
    hp.measurable.aemeasurable hm'.aestronglyMeasurable
  rw [hp.map_eq] at hi
  simp only [comp_apply] at he
  rw [hv,hE,← hi] at he
  have hg : (∫ w, Poisson.action (intensity a) (F w) ∂base a) =
      ∫ q, Poisson.toll (F q.1 q.2) ∂coins a := (integral_prod _ hb.int).symm
  rw [hg] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb.le (by norm_num)) _)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.from_action

