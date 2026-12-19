import checks.StoppedOscillation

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

open Poisson (clockGrid grid_count grid_times crossing grid_bound peak)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Dᵣ" => oscillation a d μ ν τ r

include H

lemma osc_dominates :
    ∀ᵐ w ∂P₀, ∀ s ∈ Icc (0:ℝ) r, |Iₜ s w| ≤ Dᵣ w := by
  filter_upwards [osc_bdd R H,H.right] with w hb hw s hs
  have he (t) (ht : t ∈ clockGrid r) : |Iₜ t w| ≤ Dᵣ w :=
    le_csSup (hb.mono (image_mono (grid_times R.length))) (mem_image_of_mem _ ht)
  rcases hs.2.eq_or_lt with h|h
  · exact he s (Or.inl h)
  obtain ⟨q,hq,_,hl⟩ := Paper.short_sequence s
  have hm : Tendsto q atTop (𝓝[>] s) :=
    hl.mono_right (nhdsWithin_mono _ inter_subset_right)
  have hc := hm.mono_right nhdsWithin_le_nhds
  have hy : Tendsto (fun n => τ w+q n) atTop (𝓝[≥] (τ w+s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.const_add _,.of_forall fun n => add_le_add_right (hq n) _⟩
  have hd := ((continuousWithinAt_Ioi_iff_Ici.mp (hw _)).tendsto.comp hy).sub_const (Mₜ (τ w) w)
  simp only [max_eq_left ((R.advance hs).mem w).1] at hd
  refine le_of_tendsto hd.abs ?_
  filter_upwards [hl.eventually self_mem_nhdsWithin,hc.eventually (gt_mem_nhds h)] with n hn hn'
  have ht : q n ∈ Icc (0:ℝ) r := ⟨hs.1.trans (hq n),hn'.le⟩
  simp only [comp_apply,max_eq_left ((R.advance ht).mem w).1]
  exact he _ (Or.inr ⟨hn.1,ht⟩)

theorem real_oscillation : peak (Iₜ) r =ᵐ[base a] Dᵣ := by
  filter_upwards [osc_bdd R H,osc_dominates R H] with w hb hd
  have he : (clockGrid r).Nonempty := ⟨r,Or.inl rfl⟩
  exact le_antisymm (csSup_le ((nonempty_Icc.mpr R.length).image _)
    (forall_mem_image.mpr hd)) (csSup_le_csSup hb (he.image _) (image_mono (grid_times R.length)))

lemma osc_hits (v) :
    {w | v < Dᵣ w} =ᵐ[base a] crossing (clockGrid r) (Iₜ) v := by
  filter_upwards [osc_bdd R H] with w hb
  have he : (clockGrid r).Nonempty := ⟨r,Or.inl rfl⟩
  have ha := hb.mono (image_mono (grid_times R.length))
  simp only [oscillation,lt_csSup_iff ha (he.image _)]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hv⟩
    exact ⟨t,ht,(grid_times R.length ht).1,hv,mem_univ _⟩
  · rintro ⟨t,ht,_,hv,_⟩
    exact ⟨_,⟨t,ht,rfl⟩,hv⟩

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.osc_dominates
#print axioms StableHeat.Cut.ShortDip.real_oscillation
#print axioms StableHeat.Cut.ShortDip.osc_hits

