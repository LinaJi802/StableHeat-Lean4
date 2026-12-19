import checks.FirstDip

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

open Poisson (clockGrid grid_count grid_times)

lemma entry_exact (hT : 0 ≤ T) (hg : IsRightContinuous (fun t => g (max t 0)))
    (hf : MonotoneOn f (Icc 0 T)) : entry T f g = debut T f g := by
  have ha : BddBelow (insert T {s ∈ Icc 0 T | g s < f s}) := by
    refine ⟨0,?_⟩
    rintro s (rfl|hs)
    · exact hT
    exact hs.1.1
  apply le_antisymm
  · refine le_csInf (insert_nonempty ..) ?_
    rintro s (rfl|hs)
    · exact (entry_mem hT ..).2
    exact entry_le hg hf hs.1 hs.2
  refine le_csInf (insert_nonempty ..) ?_
  rintro s (rfl|hs)
  · exact csInf_le ha (mem_insert ..)
  exact csInf_le ha (Or.inr ⟨grid_times hT hs.1,hs.2⟩)

theorem entry_touches (hg : IsRightContinuous (fun t => g (max t 0)))
    (hm : MonotoneOn f (Icc 0 T)) (hf : Continuous f)
    (he : ∃ s ∈ Icc (0:ℝ) T, g s < f s) :
    g (entry T f g) ≤ f (entry T f g) := by
  obtain ⟨s,hs,h⟩ := he
  have hT := hs.1.trans hs.2
  have ha := entry_le hg hm hs h
  have hi := entry_mem hT f g
  by_contra! hn
  let t := entry T f g
  have ht : t < T := by
    rcases ha.eq_or_lt with e|e
    · rw [e] at hn
      exact False.elim (hn.not_ge h.le)
    exact e.trans_le hs.2
  have h₁ : f t < g (max t 0) := by rw [max_eq_left hi.1]; exact hn
  have h₂ : ∀ᶠ u in 𝓝[>] t, f u < g (max u 0) :=
    ((hf.continuousWithinAt (s := Ioi t)).tendsto.eventually_lt (hg t).tendsto h₁)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂
  rcases (entry_lt (f := f) (g := g) hT).mp
      (lt_min ht (show t < b from hb)) with he|⟨u,hu,hu',hl⟩
  · exact he.not_ge (min_le_left ..)
  have hv := grid_times hT hu
  rcases (entry_le hg hm hv hu').eq_or_lt with e|e
  · rw [e] at hn
    exact hn.not_ge hu'.le
  have he : f u < g (max u 0) := hb' ⟨e,hl.trans_le (min_le_right ..)⟩
  rw [max_eq_left hv.1] at he
  exact he.not_ge hu'.le

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.entry_exact
#print axioms StableHeat.Cut.ShortDip.entry_touches

