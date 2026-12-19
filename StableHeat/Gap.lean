import StableHeat.Gap.Upper
import StableHeat.Gap.Decay
import StableHeat.Mix

/-! Equality between the variational spectral gap and the Gaussian semigroup rate in Proposition 3.2. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


open Heat Mix SPDE Poisson

theorem gap_eq (ha : a ∈ Ioo (1:ℝ) 2) : gap a = delta a :=
  le_antisymm (gap_upper ha) (gap_lower ha)

theorem sharp (ha : a ∈ Ioo (1:ℝ) 2) :
    IsGreatest (exps a) (p a - Lambda a) := by
  have h := delta_bounds ha
  rw [delta_eq ha] at h
  obtain ⟨Q⟩ := frame ha
  refine ⟨⟨⟨h.1.le,by linarith [h.2]⟩,Q,(sharp_decay Q).gaussian⟩,?_⟩
  rintro d ⟨hd,R,hR⟩
  exact odd_test R (hR.uniform hd.1)

def omegaStar (a : ℝ) := min (min 1 ((a-1)*ρ a (Lambda a))) (delta a) / 6

theorem omega_eq (ha : a ∈ Ioo (1:ℝ) 2) : omega a = omegaStar a := by
  rw [omega,gap_eq ha]; rfl

theorem omega_explicit (ha : a ∈ Ioo (1:ℝ) 2) :
    omega a = min (min 1 ((a-1)*ρ a (Lambda a))) (p a - Lambda a) / 6 := by
  rw [omega_eq ha,omegaStar,delta_eq ha]

variable {μ : SPDE.State} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω}

/-- Proposition 3.2 with the gap defined as the difference of eigenvalues. -/
theorem mix (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hb : 0 < b)
    (S : Solution N μ X u) :
    0 < omegaStar a ∧ ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1 → ∀ ε ∈ Ioc (0:ℝ) 1,
      (let Q := biased P a ε u z.1 z.2
       total P a ε u z.1 z.2 ∈ Icc (c * ε^ρ a (Lambda a)) (C * ε^ρ a (Lambda a)) ∧
       IsProbabilityMeasure Q ∧
       (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, Gaussian b L f →
         (∫ ω, 1 - Observable a X z.1 z.2 h f ω ∂Q) ≤ C*L^(a-1)) ∧
       (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, Gaussian b 1 f → Gaussian b 1 g →
         |Mix.covariance Q (Observable a X z.1 z.2 h f) (Observable a X z.1 z.2 l g)| ≤
           C*(h/l)^omegaStar a)) := by
  simpa only [omega_eq ha] using Mix.mix ha hμ hb S

end StableHeat.Gap

