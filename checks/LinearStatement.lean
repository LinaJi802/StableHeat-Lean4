import checks.SpectralStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- Lemma 2.4. The differential assumptions only concern t > t₀.
The spatial and time derivatives, the initial bound, the bounded
strips and the positive time shift condition are displayed explicitly. -/
def Lemma24 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ c > 0, ∀ c' ∈ Ioo (0:ℝ) 4,
    ∃ C > 0, ∀ t₀ > 0, ∀ η ≥ 0, ∀ H, H = t₀+η → ∀ L, c ≤ L * H^gamma a →
    ∀ V, Point a L V → ∀ D : ℝ, ∀ Z X XX T : Field,
    ContinuousOn (uncurry Z) (Ici t₀ ×ˢ univ) →
    (∀ t > t₀, ∀ x, HasDerivAt (Z t) (X t x) x ∧ HasDerivAt (X t) (XX t x) x ∧
      HasDerivAt (fun r => Z r x) (T t x) t) →
    (∀ t ≥ t₀, ∀ x, 0 ≤ Z t x) →
    (∀ b ≥ t₀, ∃ B : ℝ, ∀ t ∈ Icc t₀ b, ∀ x, Z t x ≤ B) →
    (∀ t > t₀, ∀ x, T t x ≤ 1/2*XX t x - a * V (t+η) x ^ (a-1) * Z t x) →
    (∀ x, Z t₀ x ≤ D * H ^ (-power a) * exp (-(x^2)/(c'*H))) →
    ∀ t ≥ t₀, sSup (range fun x => |Z t x|) ≤ C*D*H^(rho a)*(t+η)^(-Λ a-1/2)

end Manuscript

#print axioms Manuscript.Lemma24

