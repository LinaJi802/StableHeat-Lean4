import checks.TranslatingInitialState

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

lemma recenter_lim {ι : Type*} {l : Filter ι} {u : ι → State} {v : ι → ℝ}
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => recenter (v i) (u i)) l (𝓝 (recenter x μ)) := by
  have hm : Tendsto (fun i => (recenter (v i) (u i)).mass) l (𝓝 (recenter x μ).mass) := by
    simp_rw [recenter_mass]
    exact (FiniteMeasure.continuous_mass.tendsto μ).comp hu
  by_cases hμ : μ = 0
  · have he : recenter x μ = 0 := by
      apply FiniteMeasure.toMeasure_injective
      rw [recenter,FiniteMeasure.toMeasure_map,hμ]
      exact Measure.map_zero _
    rw [he] at hm ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  refine (FiniteMeasure.tendsto_normalize_iff_tendsto (recenter_ne hμ x)).mp ⟨?_,hm⟩
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hu hμ
  have hd := (continuous_diracProba.tendsto x).comp hv
  have h := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hn.prodMk_nhds hd)
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (show Continuous (fun z : ℝ × ℝ => z.1-z.2) by fun_prop)
  rw [shift_prob x hμ]
  refine he.congr' ?_
  filter_upwards [hu.eventually (eventually_ne_nhds hμ)] with i hi
  exact (shift_prob (v i) hi).symm

lemma continuous_recenter : Continuous (fun u : State × ℝ => recenter u.2 u.1) :=
  continuous_iff_continuousAt.mpr fun _ => recenter_lim continuousAt_fst continuousAt_snd

lemma compact_recenter {K : Set State} (hK : IsCompact K) (B : ℝ) :
    IsCompact ((fun u : State × ℝ => recenter u.2 u.1) '' (K ×ˢ Icc (-B) B)) :=
  (hK.prod isCompact_Icc).image continuous_recenter

lemma undo_recenter (x : ℝ) (μ : State) :
    recenter (-x) (recenter x μ) = μ := by
  apply FiniteMeasure.toMeasure_injective
  rw [recenter,FiniteMeasure.toMeasure_map,recenter,FiniteMeasure.toMeasure_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (μ : Measure ℝ)) using 2
  ext y
  simp

end StableHeat.Cut

#print axioms StableHeat.Cut.recenter_lim
#print axioms StableHeat.Cut.continuous_recenter
#print axioms StableHeat.Cut.compact_recenter
#print axioms StableHeat.Cut.undo_recenter

