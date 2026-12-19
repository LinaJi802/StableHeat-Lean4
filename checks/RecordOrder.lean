import checks.BranchEvolution
import StableHeat.Stability.Order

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

open Side

lemma order_meas : MeasurableSet {p : State × State | (p.2 : Measure ℝ) ≤ p.1} := by
  suffices hh : IsClosed {p : State × State | (p.2 : Measure ℝ) ≤ p.1} from hh.measurableSet
  apply IsSeqClosed.isClosed
  exact fun _ _ h ht => closed_order ht.snd_nhds ht.fst_nhds (Eventually.of_forall h)

def ordered (T : ℝ) (R : Record) :=
  ∀ t ∈ Icc (0:ℝ) T, (low.trace t R : Measure ℝ) ≤ high.trace t R

lemma ordered_iff (ht : 0 ≤ T) (R : Record) :
    ordered T R ↔ ∀ q : ℚ,
      (low.trace (sampleTime T q) R : Measure ℝ) ≤ high.trace (sampleTime T q) R := by
  refine ⟨fun h q => h _ ⟨sample_nn ht q,sample_le _ _⟩,?_⟩
  intro h t hh
  obtain ⟨q,hq,hl⟩ := sample_limit hh.1 hh.2
  have hg : Tendsto (fun n => sampleTime T (q n)) atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hq⟩
  have hd (j : Side) : Tendsto (fun n => j.trace (sampleTime T (q n)) R) atTop
      (𝓝 (j.trace t R)) :=
    (isRightContinuous_iff_continuousWithinAt_Ici.mp
      (readState_cadlag (j.view R)).isRightContinuous t).tendsto.comp hg
  exact closed_order (hd low) (hd high) (Eventually.of_forall fun n => h (q n))

lemma mordered (ht : 0 ≤ T) : MeasurableSet {R | ordered T R} := by
  simp only [ordered_iff ht,ofPred_forall]
  exact MeasurableSet.iInter fun q => ((high.mtrace _).prodMk (low.mtrace _)) order_meas

lemma ordered_map (ht : 0 ≤ T) (hz : Measurable Z)
    (hx : Matches P high Z X) (hy : Matches P low Z Y)
    (ho : ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T, (Y t w : Measure ℝ) ≤ X t w) :
    ∀ᵐ R ∂P.map Z, ordered T R := by
  refine (ae_map_iff hz.aemeasurable (mordered ht)).mpr ?_
  filter_upwards [hx,hy,ho] with w h₁ h₂ h₃ t hh
  rw [h₁.2,h₂.2,max_eq_left hh.1]
  exact h₃ t hh

end StableHeat.Restart

#print axioms StableHeat.Restart.order_meas
#print axioms StableHeat.Restart.ordered_iff
#print axioms StableHeat.Restart.mordered
#print axioms StableHeat.Restart.ordered_map

