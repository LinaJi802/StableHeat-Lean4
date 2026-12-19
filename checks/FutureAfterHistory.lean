import checks.FutureAfterCandidate

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}


theorem future_on_trace (hA : Trace a j k A) :
    ((sample a).restrict A).map (afterRank a j k) =
      sample a A • (base a).map N := by
  ext V hV
  have hm := afterRank_meas a j k
  rw [Measure.map_apply hm hV,Measure.restrict_apply (hm hV),
    smul_apply,smul_eq_mul,Randomized.sample,
    Measure.prod_apply_symm ((hm hV).inter hA.meas),Measure.prod_apply_symm hA.meas,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun c => ?_
  have hh := congrArg (fun ν : Measure (Measure Mark) => ν V) (future_section hA c)
  have hu : Measurable (fun w => afterRank a j k (w,c)) :=
    hm.comp (measurable_id'.prodMk measurable_const)
  rw [Measure.map_apply hu hV,Measure.restrict_apply (hu hV),smul_apply,
    smul_eq_mul] at hh
  exact hh

def incoming (a : ℝ) (j k : ℕ) := afterRank a j k ∘ forget (sample a)

lemma incoming_meas (a j k) : Measurable (incoming a j k) :=
  (afterRank_meas ..).comp (mforget _)

/-- For every event in the completed, right-continuous stopped history
including all the uniforms, the future rain still has its initial law. -/
theorem future_after_history (hd : MeasurableSet[information a j k] D) :
    ((law a).restrict D).map (incoming a j k) =
      law a D • (base a).map N := by
  obtain ⟨A,hA,he⟩ := trace_exists hd
  have hp := completion_preserves (sample a)
  rw [Measure.restrict_congr_set he,measure_congr he,hp.measure_preimage hA.meas.nullMeasurableSet,
    ← future_on_trace hA,incoming,← Measure.map_map (afterRank_meas ..) hp.measurable]
  congr 1
  rw [← Measure.restrict_map hp.measurable hA.meas,hp.map_eq]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.future_on_trace
#print axioms StableHeat.Cut.Ranked.incoming_meas
#print axioms StableHeat.Cut.Ranked.future_after_history

