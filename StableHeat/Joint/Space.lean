import StableHeat.Poisson.Adapted
import StableHeat.Poisson.Split
import StableHeat.Loeb.Conditional

/-! One probability space, filtration and underlying Poisson configuration for all cutoff sequences. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
variable {a s t r : ℝ} {f : Mark → ℝ}


abbrev Space := Sample World
abbrev dist (a : ℝ) := Loeb.law (base a)

def stages (a : ℝ) : Filtration ℝ (inferInstance : MeasurableSpace Space) where
  seq t := sigma (flow a t)
  mono' := fun _ _ h => sigma_mono ((flow a).mono h)
  le' := fun t => sigma_mono ((flow a).le t)

def proj (a : ℝ) := (projection (intensity a)).choose

lemma proj_spec (a : ℝ) : Projection (base a) (proj a) :=
  (projection (intensity a)).choose_spec

abbrev Room (a : ℝ) := Aug (dist a)
abbrev Q (a : ℝ) := (dist a).completion
abbrev F (a : ℝ) := augment (dist a) (stages a).rightCont
abbrev back (a : ℝ) := forget (dist a)
abbrev config (a : ℝ) : Room a → World := proj a ∘ back a

lemma preserves (a : ℝ) : MeasurePreserving (config a) (Q a) (base a) :=
  (proj_spec a).preserving.comp (completion_preserves _)

lemma adapted (a t : ℝ) : Measurable[F a t, stages a t] (back a) :=
  (augment_adapted (dist a) _ t).mono le_rfl ((stages a).le_rightCont t)

lemma config_adapted (a t : ℝ) : Measurable[F a t, flow a t] (config a) := by
  intro A hA
  exact ⟨diag A,(stages a).le_rightCont t _ (mev fun _ => hA),
    (proj_spec a).event ((flow a).le t _ hA)⟩

def Factor (a s : ℝ) (g : World → ℝ) :=
  ∀ A, MeasurableSet[flow a s] A → (∫ ω in A, g ω ∂base a) =
    (base a).real A * ∫ ω, g ω ∂base a

lemma factor {g : World → ℝ} {c : ℝ}
    (h : ∀ A, MeasurableSet[flow a s] A → (∫ ω in A, g ω ∂base a) = (base a).real A * c) :
    Factor a s g := by
  have he := h univ MeasurableSet.univ
  rw [Measure.restrict_univ,probReal_univ,one_mul] at he
  exact fun A hA => by rw [h A hA,he]

lemma Factor.transfer {g : World → ℝ} (h : Factor a s g) (hg : Measurable g)
    (hi : Integrable g (base a)) {B : Set Space} (hB : MeasurableSet[stages a s] B) :
    (∫ w in B, g (proj a w) ∂dist a) = (dist a).real B * ∫ ω, g ω ∂base a := by
  let c := ∫ ω, g ω ∂base a
  have hu := set_transfer ((flow a).le s) (UI.fixed hg hi)
    (UI.fixed measurable_const (integrable_const c)) ((proj_spec a).tracks hg)
    (Tracks.const (base a) c) (hg.comp (proj_spec a).meas) measurable_const
    (fun _ A hA => by rw [h A hA,setIntegral_const,smul_eq_mul]) B hB
  rw [setIntegral_const,smul_eq_mul] at hu
  exact hu

lemma factor_limit {g d : World → ℝ} {G : ℕ → World → ℝ}
    (mg : ∀ n, Measurable (G n)) (hi : Integrable d (base a))
    (hb : ∀ n, ∀ᵐ ω ∂base a, |G n ω| ≤ d ω)
    (ht : ∀ᵐ ω ∂base a, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)))
    (hf : ∀ n, ∃ r > s, Factor a r (G n))
    {B : Set Space} (hB : MeasurableSet[(stages a).rightCont s] B) :
    (∫ w in B, g (proj a w) ∂dist a) = (dist a).real B * ∫ ω, g ω ∂base a := by
  have hp := (proj_spec a).preserving
  have hu (n) : ∀ᵐ ω ∂base a, ‖G n ω‖ ≤ d ω := by simpa using hb n
  have hh := tendsto_integral_of_dominated_convergence _ (fun n => (mg n).aestronglyMeasurable) hi hu ht
  have hl : Tendsto (fun n => ∫ w in B, G n (proj a w) ∂dist a) atTop
      (𝓝 (∫ w in B, g (proj a w) ∂dist a)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => ((mg n).comp hp.measurable).aestronglyMeasurable)
      (hp.integrable_comp_of_integrable hi).integrableOn (fun n =>
        ae_restrict_of_ae (hp.quasiMeasurePreserving.ae (hu n))) (ae_restrict_of_ae
          (hp.quasiMeasurePreserving.ae ht))
  refine tendsto_nhds_unique_of_eventuallyEq hl (hh.const_mul _) (Eventually.of_forall fun n => ?_)
  obtain ⟨r,hr,h⟩ := hf n
  rw [Filtration.rightCont_eq] at hB
  exact h.transfer (mg n) (hi.mono' (mg n).aestronglyMeasurable (hu n))
    (MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp hB r) hr)

end StableHeat.Joint
