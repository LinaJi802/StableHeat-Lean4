import checks.UnweightedJumps

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}

lemma across_cadlag (hc : IsCadlag g₀) (t : ℝ) :
    Across g₀ t (g₀ t - Function.leftLim g₀ t) :=
  ⟨_,_,(hc.tendsto_nhdsLT_leftLim t).mono_left (nhdsWithin_mono _ inter_subset_right),
    (hc.isRightContinuous t).tendsto.mono_left (nhdsWithin_mono _ inter_subset_right),rfl⟩

lemma barrier (hc : IsCadlag g₀)
    (hj : ∀ t ∈ Ioc 1 2, Function.leftLim g₀ t ≤ g₀ t)
    (h₁ : 0 < g₀ 1) (hb : ∀ r ∈ Icc 1 2, g₀ 1 ^ 2 ≤ g₀ r ^ 2) :
    ∀ r ∈ Icc 1 2, g₀ 1 ≤ g₀ r := by
  let S := {r ∈ Icc (1:ℝ) 2 | g₀ r ≤ 0}
  have hn : ∀ r ∈ Icc 1 2, 0 < g₀ r := by
    intro r hr
    by_contra! hh
    have hs : S.Nonempty := ⟨r,hr,hh⟩
    have hd : BddBelow S := ⟨1,fun _ h => h.1.1⟩
    let t := sInf S
    have ht : t ∈ Icc 1 2 := ⟨le_csInf hs fun _ h => h.1.1,
      (csInf_le hd (show r ∈ S from ⟨hr,hh⟩)).trans hr.2⟩
    have ht' : g₀ t ≤ 0 := by
      by_cases hy : t ∈ S
      · exact hy.2
      obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sInf hs hd
      have hl : Tendsto u atTop (𝓝[>] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hu,.of_forall fun n => ?_⟩
        exact lt_of_le_of_ne (csInf_le hd (hm n)) fun he => hy (by rw [show t = u n from he]; exact hm n)
      exact le_of_tendsto ((hc.isRightContinuous t).tendsto.comp hl)
        (.of_forall fun n => (hm n).2)
    have hlt : 1 < t := lt_of_le_of_ne ht.1 fun he => h₁.not_ge (he.symm ▸ ht')
    have hl : g₀ 1 ≤ Function.leftLim g₀ t := by
      refine ge_of_tendsto (hc.tendsto_nhdsLT_leftLim t) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds hlt),
        self_mem_nhdsWithin] with y h₁y hyt
      have hy : y ∈ Icc (1:ℝ) 2 := ⟨h₁y, (show y < t from hyt).le.trans ht.2⟩
      have hp : 0 < g₀ y := lt_of_not_ge fun h =>
        (show y < t from hyt).not_ge (csInf_le hd (show y ∈ S from ⟨hy,h⟩))
      nlinarith [hb y hy]
    exact h₁.not_ge ((hl.trans (hj t ⟨hlt,ht.2⟩)).trans ht')
  intro r hr
  nlinarith [hb r hr,hn r hr]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.across_cadlag
#print axioms Manuscript.Mesh.barrier

