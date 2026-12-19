import checks.TerminalWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

lemma look_limit (hs : s ∈ Icc (0:ℝ) T) :
    Tendsto (fun j => look T (Round.idx j s)) atTop (𝓝[Icc s T] s) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh := (tendsto_nhdsWithin_iff.mp (Round.limit s)).1
    have ht := (hh.max (tendsto_const_nhds (x := (0:ℝ)))).min (tendsto_const_nhds (x := T))
    rw [max_eq_left hs.1,min_eq_left hs.2] at ht
    exact ht
  exact .of_forall fun j =>
    ⟨le_min ((Round.spec j s).1.le.trans (le_max_left _ _)) hs.2,min_le_right _ _⟩

theorem Process.history [IsFiniteMeasure Q] (hx : Process Q N T ρ X X₀ 0 J)
    (ht : 0 ≤ T) (hn : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, 0 ≤ X r w) :
    PastLaw Q (Q.withDensity (high X T)) ℱ T (high X) := by
  refine ⟨ht,withDensity_absolutelyContinuous _ _,
    fun _ hs => (hx.trace.weight hs).meas.ennreal_ofReal.aemeasurable,
    fun _ hs _ => hx.terminal hn hs,?_,?_⟩
  · obtain ⟨B,hB⟩ := hx.trace.bound
    refine ⟨ENNReal.ofReal B,ENNReal.ofReal_lt_top,?_⟩
    filter_upwards [hB] with w hw r hr
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hw r hr))
  · filter_upwards [hx.trace.right] with w hw r hr
    have hm := Ioc_subset_Icc_self hr
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hw r hm).comp (look_limit hm))

lemma history_prob [IsProbabilityMeasure Q] {Q' : Measure Ω} (h : PastLaw Q Q' ℱ T (high L))
    (h₀ : ∀ᵐ w ∂Q, L 0 w = 1) : IsProbabilityMeasure Q' := by
  constructor
  rw [h.past 0 ⟨le_rfl,h.time⟩ univ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ = ∫⁻ _w, (1 : ℝ≥0∞) ∂Q := lintegral_congr_ae (h₀.mono fun _ hw => by simp [high,hw])
    _ = _ := by simp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.look_limit
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.history
#print axioms StableHeat.Growth.Sampling.Quadratic.history_prob

