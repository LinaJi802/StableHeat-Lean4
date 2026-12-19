import checks.PositiveStartEvent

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

theorem variance_drop (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) :
    ¬ (∀ t ∈ Icc (1:ℝ) 2, ∀ᵐ w ∂P, I 1 w ^ 2 ≤ I t w ^ 2) := by
  intro h
  apply future_mark R.toNoise ha (start_mem hi) (start_positive ha hd hμ hi)
  filter_upwards [hi.cadlag,unmoved ha hd hμ hi h,upwards ha hd hμ hi (by norm_num)]
    with w hc hw hj hp p ht
  have hv : p.1 ∈ Ioo (0:ℝ) 3 :=
    ⟨zero_lt_one.trans ht.1,ht.2.trans_lt (by norm_num)⟩
  have he := unclipped (W := fun r => I r w) hc hv.1
  have hl : Tendsto (fun r => I (max r 0) w) (𝓝[<] p.1) (𝓝 (I 1 w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht.1)]
      with r hr hr'
    rw [max_eq_left (zero_le_one.trans (show 1 ≤ r from hr'))]
    exact (hw hp _ ⟨hr',(show r < p.1 from hr).le.trans ht.2⟩).symm
  have hu := tendsto_nhds_unique (hc.tendsto_nhdsLT_leftLim p.1) hl
  by_contra hn
  have hh := (hj p.1 hv _ he).2 p rfl hn
  rw [hu,max_eq_left hv.1.le,hw hp _ ⟨ht.1.le,ht.2⟩,sub_self] at hh
  exact lt_irrefl _ hh

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.variance_drop

