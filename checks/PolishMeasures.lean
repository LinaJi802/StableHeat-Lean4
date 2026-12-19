import checks.TightCoordinates
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section
namespace StableHeat.Restart.Space
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
open Loeb (weightAt weightAt_pos weightAt_zero)
variable {v : Atlas} {X : ℕ → FiniteMeasure E}

lemma atlas_image : range (coordinates (E := E)) =
    closure (range (coordinates (E := E))) ∩ {v | no_escape v} := by
  ext w
  constructor
  · rintro ⟨μ,rfl⟩
    exact ⟨subset_closure (mem_range_self _),coordinates_tight μ⟩
  rintro ⟨hw,ht⟩
  obtain ⟨z,hz,he⟩ := mem_closure_iff_seq_limit.mp hw
  choose Y hY using hz
  have hu : Tendsto (fun i => coordinates (Y i)) atTop (𝓝 w) := by simpa only [hY]
  obtain ⟨K,hK,hmem⟩ := compact hu ht
  obtain ⟨μ,_,hμ⟩ := (hK.image continuous).isClosed.mem_of_tendsto hu
    (Eventually.of_forall fun i => mem_image_of_mem _ (hmem i))
  exact ⟨μ,hμ⟩

theorem atlas_gdelta : IsGδ (range (coordinates (E := E))) := by
  have hh : {v | no_escape v} = ⋂ k : ℕ, ⋃ n : ℕ,
      {v : Atlas | v.2.2 n < (weightAt k:ℝ)} := by ext; simp [no_escape]
  rw [atlas_image,hh]
  exact isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen (fun k => isOpen_iUnion fun n =>
    isOpen_lt ((continuous_apply n).comp continuous_snd.snd) continuous_const))

theorem reflect {μ : FiniteMeasure E}
    (h : Tendsto (fun i => coordinates (X i)) atTop (𝓝 (coordinates μ))) :
    Tendsto X atTop (𝓝 μ) := by
  obtain ⟨K,hK,hX⟩ := compact h (coordinates_tight μ)
  refine tendsto_nhds.mpr fun A ha hm => ?_
  have h₁ := ((hK.inter_right ha.isClosed_compl).image continuous).isClosed
  have h₂ : coordinates μ ∉ coordinates '' (K ∩ Aᶜ) := by
    rintro ⟨ν,⟨_,hn⟩,he⟩
    exact hn ((injective he).symm ▸ hm)
  filter_upwards [h.eventually (h₁.isOpen_compl.mem_nhds h₂)] with n hn
  by_contra hu
  exact hn (mem_image_of_mem _ ⟨hX n,hu⟩)

def homeo (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] :
    FiniteMeasure E ≃ₜ range (coordinates (E := E)) := by
  let e := Equiv.ofInjective (coordinates (E := E)) injective
  refine ⟨e,continuous.subtype_mk _,continuous_iff_seqContinuous.mpr ?_⟩
  intro u x hu
  apply reflect
  have he (w) : coordinates (e.symm w) = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  change Tendsto (fun i => coordinates (e.symm (u i))) atTop (𝓝 (coordinates (e.symm x)))
  simp only [he]
  exact (continuous_subtypeVal.tendsto _).comp hu

theorem state_polish : PolishSpace (FiniteMeasure E) := by
  let := (atlas_gdelta (E := E)).polishSpace
  exact (homeo E).isClosedEmbedding.polishSpace

end StableHeat.Restart.Space

#print axioms StableHeat.Restart.Space.atlas_gdelta
#print axioms StableHeat.Restart.Space.reflect
#print axioms StableHeat.Restart.Space.state_polish

