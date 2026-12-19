import checks.UniformTail
import StableHeat.Joint.Compact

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
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}
variable [IsProbabilityMeasure P] {Z₀ : ℕ → ℝ → Ω → ℝ}

open Loeb (weightAt weightAt_pos weightAt_zero)

omit [IsProbabilityMeasure P] in
lemma real_coe (μ : SPDE.State) (D : Set ℝ) :
    (μ : Measure ℝ).real D = (μ D : ℝ) := by
  rw [measureReal_def,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_toReal]

theorem LimitField.tight (hu : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∃ K : Set SPDE.State, IsCompact K ∧
      ∀ᵐ t ∂spanTime T, snapshot (u t w) ∈ K := by
  obtain ⟨κ,J,Z₀,_,hj,_,he⟩ := hu.uniform_tail ha hT
  filter_upwards [he,hj.cadlag] with w hw hc
  obtain ⟨e,hlim,_,ht⟩ := hw
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_norm_le
  have hh (i) : ∃ m : ℕ, e m ≤ (weightAt i:ℝ) :=
    (hlim.eventually (ge_mem_nhds (NNReal.coe_pos.mpr (weightAt_pos i)))).exists
  choose k hk using hh
  have hs (i) : IsCompact (tsupport (window (κ (k i)))) := (window_test _).2
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (SPDE.mass μ+C).toNNReal weightAt_zero hs (.inl inferInstance),?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioc] with t hp hq
  refine ⟨NNReal.coe_le_coe.mp ?_,fun i => NNReal.coe_le_coe.mp ?_⟩
  · change SPDE.mass (snapshot (u t w)) ≤ _
    rw [← (snapshot_rep hp.1).total,hp.2.1]
    have hn : ‖J t w‖ ≤ C := hC _ ⟨t,Ioc_subset_Icc_self hq,by simp only [max_eq_left hq.1.le]⟩
    exact (add_le_add le_rfl ((le_abs_self _).trans hn)).trans (Real.le_coe_toNNReal _)
  rw [← real_coe]
  exact ((hp.2.2 (k i)).2.1.trans (hp.2.2 (k i)).2.2).trans (hk i)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.real_coe
#print axioms Manuscript.Mesh.LimitField.tight

