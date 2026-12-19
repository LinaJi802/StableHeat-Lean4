import checks.InitialResponse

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

def allowance (μ : SPDE.State) (C S : ℝ) (n : ℕ) :=
  |SPDE.mass μ - eval μ (window n)| + 1/2 * (C/(radius n)^2*S)

lemma allowance_limit (μ : SPDE.State) (C S) :
    Tendsto (allowance μ C S) atTop (𝓝 0) := by
  have he := ((window_initial μ).const_sub (SPDE.mass μ)).abs
  have hp := (tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp radius_top)
  have hh := he.add ((hp.mul_const S).const_mul (1/2:ℝ))
  rw [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at hh
  exact hh

omit m in
lemma response_error {w : Ω} (ht : t ∈ Icc (0:ℝ) T) (hf : Integrable (Joint.panel u w) (strip T))
    (hn : ∀ z, 0 ≤ Joint.panel u w z)
    (hb : ∀ R > (0:ℝ), ∀ x, |lap (SPDE.cutoff R) x| ≤ C / R^2)
    (hi : IsCadlag (fun t => I (max t 0) w)) (hj : IsCadlag (fun t => J (max t 0) w))
    (μ : SPDE.State) (n) :
    |SPDE.mass μ + J t w - response T μ u (window n) I t w| ≤
      allowance μ C (∫ z, Joint.panel u w z ∂strip T) n + peak (J-I) T w := by
  have h₁ := alongStrip_bound hf hn (window_test n).lap_continuous.measurable
    (hb _ (radius_pos n)) ht.2
  have h₂ : |J t w - I t w| ≤ peak (J-I) T w := peak_at (I := J-I) (hj.sub hi) ht
  rw [response,min_eq_left ht.2,allowance,abs_le]
  have hh := le_abs_self (SPDE.mass μ - eval μ (window n))
  have hz := neg_le_abs (SPDE.mass μ - eval μ (window n))
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  constructor <;> linarith

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.allowance_limit
#print axioms Manuscript.Mesh.response_error

