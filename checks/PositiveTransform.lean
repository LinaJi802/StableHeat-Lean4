import checks.PrefixByMaxima
import checks.PropositionByProjection

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

def uniformGap (a L T x : ℝ) :=
  ⨆ y, |infiniteTest a T x y - diracTest a L T x y|

lemma pointwise_norm (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < T) (hL : 0 < L)
    (x) (hb : ∀ y, infiniteTest a T x y - diracTest a L T x y ≤ C) :
    (∀ y, infiniteTest a T x y - diracTest a L T x y ≤ uniformGap a L T x) ∧
      uniformGap a L T x ≤ C := by
  have hu (y) : |infiniteTest a T x y - diracTest a L T x y| ≤ C := by
    rw [abs_of_nonneg (sub_nonneg.mpr (dirac_le_infinite ha hL.le ht y x))]
    exact hb y
  refine ⟨fun y => (le_abs_self _).trans (le_ciSup (f := fun z => |infiniteTest a T x z -
    diracTest a L T x z|) ?_ y),ciSup_le hu⟩
  exact ⟨C,by rintro _ ⟨z,rfl⟩; exact hu z⟩

theorem half_laplace (S : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ {T x ε}, DensityPoint P X w T x → 1 ≤ T → 0 < ε →
      let L := pulse a ε
      let G := mass μ * uniformGap a (L/2) T x
      (∫ ω in {ω | 0 < w T ω x}, exp (-(L/2*w T ω x)) ∂P) ≤ G ∧
      G ≤ C*L^(-q a (Lambda a)) ∧ C*L^(-q a (Lambda a)) = C*ε^ρ a (Lambda a) := by
  obtain ⟨D,hD,hd⟩ := strip_deficit ha one_pos
  have hm := mass_nn μ
  refine ⟨(mass μ+1)*D/2^(-q a (Lambda a)),by positivity,?_⟩
  intro T x ε hx ht he
  have hp := zero_lt_one.trans_le ht
  have hL := pulse_pos a he
  have hv := half_pos hL
  obtain ⟨h₁,h₂⟩ := pointwise_norm ha hp hv x (hd T ht _ hv x)
  dsimp only
  rw [S.positive_laplace ha hx hv.le,mul_comm (mass μ)]
  refine ⟨transform_gap μ (dirac_data ha hv.le hp x) (infinite_data ha hp x)
    (fun y => dirac_le_infinite ha hv.le hp y x) h₁,?_,?_⟩
  · refine (mul_le_mul h₂ (le_add_of_nonneg_right zero_le_one) hm (by positivity)).trans_eq ?_
    rw [div_rpow hL.le (by norm_num)]
    ring
  · rw [pulse,← rpow_mul he.le,neg_mul_neg,gamma_q ha]

end StableHeat.Mix

#print axioms StableHeat.Mix.pointwise_norm
#print axioms StableHeat.Mix.half_laplace

