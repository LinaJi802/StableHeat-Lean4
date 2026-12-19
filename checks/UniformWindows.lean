import checks.ResponseError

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

theorem LimitField.uniform_windows (H₀ : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hj : IntegralOn N (tested a (fun _ => 1) u) T J)
    (hi : ∀ n, IntegralOn N (tested a (window n) u) T (Z₀ n)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ w ∂P, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n, ∀ t ∈ Icc (0:ℝ) T,
        |SPDE.mass μ + J t w - response T μ u (window (κ n)) (Z₀ (κ n)) t w| ≤ e n := by
  obtain ⟨C,_,hb⟩ := SPDE.cutoff_bound
  obtain ⟨κ,hκ,h⟩ := summable_peaks (e := fun n => peak (J-Z₀ n) T)
    (fun _ => peak_nonneg _ _) (fun n => (H₀.tail_peak ha hT hj (hi n)).int)
    (H₀.stochastic_limit ha hT hj hi)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [H₀.finite,hj.cadlag,ae_all_iff.mpr (fun n => (hi n).cadlag),h]
    with w hw hc hd ht
  let b := ∫ z, Joint.panel u w z ∂strip T
  have hl := ((allowance_limit μ C b).comp hκ.tendsto_atTop).add ht
  rw [add_zero] at hl
  exact ⟨_,hl,fun n _ hs => response_error hs hw (fun _ => H₀.nonneg _ _ _) hb
    (hd (κ n)) hc μ _⟩

omit [IsProbabilityMeasure P] in
theorem LimitField.common_response (H₀ : LimitField N μ T u)
    (hi : ∀ n, fieldEquation N μ T u (window n) (Z₀ n)) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂spanTime T, ∀ n,
      SPDE.pair (u t w) (window n) = response T μ u (window n) (Z₀ n) t w := by
  filter_upwards [ae_all_iff.mpr (fun n => response_ae H₀ (window_test n) (hi n))] with w hw
  exact ae_all_iff.mpr hw

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.uniform_windows
#print axioms Manuscript.Mesh.LimitField.common_response

