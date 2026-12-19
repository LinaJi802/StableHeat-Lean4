import checks.UnweightedVariance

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

lemma bare_fixed (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (ht : t ∈ Icc 0 T) :
    Poisson.IsIntegral R.toNoise False 0 t (segmentField (bare R d μ) 0 t) (I t) := by
  have hc := cost_of_square ((bare_known R d μ).segment 0 T)
    (bare_square R ha hd μ (ht.1.trans ht.2))
  have he := (hc.integral_iff (N := R.toNoise) (X := I t) (s := 0) (t := t) le_rfl ht.1)
  rw [segment_iterate _ le_rfl ht.2] at he
  exact he.mp (hi.fixed t ht)

lemma bare_condition (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    I s =ᵐ[P] P[I t | ℱ s] := by
  have hc := cost_of_square ((bare_known R d μ).segment 0 T)
    (bare_square R ha hd μ (hs.trans (hst.trans ht)))
  have he (r) (hr : r ∈ Icc 0 T) :
      Poisson.IsIntegral R.toNoise False 0 r
        (segmentField (segmentField (bare R d μ) 0 T) 0 r) (I r) := by
    rw [segment_iterate _ le_rfl hr.2]
    exact bare_fixed ha hd hi hr
  exact hc.conditional (he s ⟨hs,hst.trans ht⟩) (he t ⟨hs.trans hst,ht⟩) hs hst

lemma bare_jumps (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioo 0 T, ∀ v : ℝ, Across (fun r => I r w) t v →
      v = ∫ p in Cloud.level t, bare R d μ w p ∂R.N w := by
  have he := bare_fixed ha hd hi ⟨hT,le_rfl⟩
  have hj := he.local_jump (I := I) (σ := fun _ => T)
    ((bare_known R d μ).segment 0 T) hT (fun _ => le_rfl)
    (fun r hr => (bare_condition ha hd hi hr.1 hr.2 le_rfl).mono fun _ hw _ => hw)
  filter_upwards [hj] with w hw t ht v hv
  rw [hw t ht v hv]
  refine setIntegral_congr_fun (Cloud.mlevel _) (fun p hp => ?_)
  exact ite_eq_left (show p.1 ∈ Ioc (0:ℝ) T by rw [show p.1 = t from hp]; exact ⟨ht.1,ht.2.le⟩)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_fixed
#print axioms Manuscript.Mesh.bare_condition
#print axioms Manuscript.Mesh.bare_jumps

