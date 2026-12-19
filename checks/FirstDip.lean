import checks.ShortDipEstimate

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

def hits (T : ℝ) (f g : ℝ → ℝ) := {s ∈ clockGrid T | g s < f s}
def entry (T : ℝ) (f g : ℝ → ℝ) := sInf (insert T (hits T f g))
def debut (T : ℝ) (f g : ℝ → ℝ) := sInf (insert T {s ∈ Icc 0 T | g s < f s})

lemma hits_bdd (hT : 0 ≤ T) (f g) : 0 ∈ lowerBounds (insert T (hits T f g)) := by
  rintro s (rfl|h)
  · exact hT
  exact (grid_times hT h.1).1

lemma entry_mem (hT : 0 ≤ T) (f g) : entry T f g ∈ Icc 0 T :=
  ⟨le_csInf (insert_nonempty ..) (hits_bdd hT f g),
    csInf_le ⟨0,hits_bdd hT f g⟩ (mem_insert ..)⟩

lemma entry_lt (hT : 0 ≤ T) :
    entry T f g < t ↔ T < t ∨ ∃ s ∈ clockGrid T, g s < f s ∧ s < t := by
  rw [entry,csInf_lt_iff ⟨0,hits_bdd hT f g⟩ (insert_nonempty ..)]
  constructor
  · rintro ⟨s,rfl|hs,ht⟩
    · exact Or.inl ht
    exact Or.inr ⟨s,hs.1,hs.2,ht⟩
  · rintro (ht|⟨s,hs,hg,ht⟩)
    · exact ⟨_,mem_insert ..,ht⟩
    exact ⟨s,Or.inr ⟨hs,hg⟩,ht⟩

lemma entry_le (hg : IsRightContinuous (fun t => g (max t 0)))
    (hf : MonotoneOn f (Icc 0 T)) (hs : s ∈ Icc 0 T) (h : g s < f s) :
    entry T f g ≤ s := by
  have hT := hs.1.trans hs.2
  rcases hs.2.eq_or_lt with he|he
  · exact (entry_mem hT f g).2.trans_eq he.symm
  by_contra! hn
  have hl : g (max s 0) < f s := by rwa [max_eq_left hs.1]
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hg s).tendsto.eventually (gt_mem_nhds hl))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show s < b from hb) (lt_min he hn))
  rw [lt_min_iff,lt_min_iff] at hq'
  have hq₀ : (q:ℝ) ∈ Icc 0 T := ⟨hs.1.trans hq.le,hq'.2.1.le⟩
  have hq₁ : g (max q 0) < f s := hb' ⟨hq,hq'.1⟩
  rw [max_eq_left hq₀.1] at hq₁
  exact (lt_irrefl _ ((entry_lt hT).mpr (Or.inr
    ⟨q,Or.inr ⟨⟨q,rfl⟩,hq₀⟩,hq₁.trans_le (hf hs hq₀ hq.le),hq'.2.2⟩)))

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.entry_mem
#print axioms StableHeat.Cut.ShortDip.entry_lt
#print axioms StableHeat.Cut.ShortDip.entry_le

