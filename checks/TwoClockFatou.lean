import checks.WindowInMeasure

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
open HalfLine (supNorm supNorm_bound)
variable {Iₙ Jₙ : ℕ → ℝ → Ω → ℝ} {Wₙ : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma two_clock_bound (hi : IntegralOn N D₁ T I) (hT : 1 ≤ T)
    (hp : Budget P (fun w => peak I T w ^ 2) C) :
    Budget P (fun w => max (I 1 w ^ 2) (I T w ^ 2)) C := by
  have h₁ : (1:ℝ) ∈ Icc 0 T := ⟨zero_le_one,hT⟩
  have h₂ : T ∈ Icc 0 T := ⟨zero_le_one.trans hT,le_rfl⟩
  have hm (s) (hs : s ∈ Icc 0 T) : Measurable (fun w => I s w ^ 2) :=
    ((hi.adapted _ hs).mono (ℱ.le _) le_rfl).pow_const 2
  apply hp.mono ((hm _ h₁).max (hm _ h₂))
    (ae_of_all _ fun _ => le_max_of_le_left (sq_nonneg _))
  filter_upwards [hi.cadlag] with w hw
  have hb (t) (ht : t ∈ Icc 0 T) : I t w ^ 2 ≤ peak I T w ^ 2 := by
    rw [← sq_abs (I t w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (peak_at hw ht) _
  exact max_le (hb _ h₁) (hb _ h₂)

omit [IsProbabilityMeasure P] in
lemma two_clock_fatou
    (hi : TendstoInMeasure P (fun n => Jₙ n 1) atTop (I 1))
    (hj : TendstoInMeasure P (fun n => Jₙ n T) atTop (I T))
    (hb : ∀ n, Budget P (fun w => max (Jₙ n 1 w ^ 2) (Jₙ n T w ^ 2)) C) :
    Budget P (fun w => max (I 1 w ^ 2) (I T w ^ 2)) C := by
  obtain ⟨i,h₁,h₂⟩ := hi.exists_seq_tendsto_ae
  obtain ⟨j,h₃,h₄⟩ := (hj.comp h₁.tendsto_atTop).exists_seq_tendsto_ae
  have he : ∀ᵐ w ∂P, Tendsto (fun n => max (Jₙ (i (j n)) 1 w ^ 2) (Jₙ (i (j n)) T w ^ 2))
      atTop (𝓝 (max (I 1 w ^ 2) (I T w ^ 2))) := by
    filter_upwards [h₂,h₄] with w hw hv
    exact ((hw.comp h₃.tendsto_atTop).pow 2).max (hv.pow 2)
  have hu := fatou_bound (fun n => (hb (i (j n))).int) (fun n => (hb (i (j n))).nn)
    he (fun n => (hb (i (j n))).le)
  exact ⟨ae_of_all _ fun _ => le_max_of_le_left (sq_nonneg _),hu.1,hu.2⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.two_clock_bound
#print axioms Manuscript.Mesh.two_clock_fatou

