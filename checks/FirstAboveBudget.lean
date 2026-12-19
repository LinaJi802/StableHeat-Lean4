import checks.SingleMassExit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

open Joint

theorem every_panel_mass (h : SPDE.Solution N₀ μ X u) :
    ∀ᵐ w ∂P, ∀ t : ℝ, Budget (strip t) (panel u w) (∫ r in Ioc 0 t, mass (X r w)) := by
  have H : Paper.Process P ℱ μ X u :=
    ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,h.represents⟩
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (H.restrict (n:ℝ)).panel_mass] with w hw
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hw n t hn.le

theorem firstAbove_budget (h : SPDE.Solution N₀ μ X u) (ha : 1 < a) :
    ∀ᵐ w ∂P, ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, ∀ b : ℝ,
      (b : WithTop ℝ) = min (t : WithTop ℝ) (firstAbove X n w) →
        Budget (strip b) (panel u w) ((n:ℝ)*t) := by
  let Y : SPDE.Path Ω := fun _ _ => 0
  have hz := zero_solves N₀ ha
  filter_upwards [every_panel_mass h,ae_mass_exit h hz,h.cadlag,hz.cadlag] with w hw he hc hd
  intro t ht n b hb
  have heq : b = capTime X Y t n w := by
    rw [← WithTop.coe_eq_coe,hb,firstAbove_eq,← he.1,cap_coe]
  subst b
  refine (hw _).bigger ?_
  exact (cost_cap (X := X) (Y := Y) hc hd ht n (Or.inl rfl)).trans
    (mul_le_mul_of_nonneg_left (cap_range ht X Y n w).2 (Nat.cast_nonneg n))

end Details

end Manuscript

#print axioms Manuscript.Details.every_panel_mass
#print axioms Manuscript.Details.firstAbove_budget

