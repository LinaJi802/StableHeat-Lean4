import StableHeat.Statement.Small
import StableHeat.Gap
import Mathlib.Probability.Moments.Covariance

/-! Proposition 3.2 on the original process. The covariance on the
left is mathlib's centered-expectation definition. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]
variable {b h : ℝ} {f : ℝ → ℝ}

def weight (a ε : ℝ) (u : SpaceDensity Ω) (z : ℝ × ℝ) (w : Ω) :=
  let v := ε^(-γ a) * densityOn u w z
  v * exp (-v)

def tilted (P : Measure Ω) (a ε : ℝ) (u : SpaceDensity Ω) (z : ℝ × ℝ) :=
  P.withDensity fun w => ENNReal.ofReal (weight a ε u z w / ∫ v, weight a ε u z v ∂P)

def Z (a : ℝ) (X : Process Ω) (z : ℝ × ℝ) (h : ℝ) (f : ℝ → ℝ) (w : Ω) :=
  exp (-(∫ y, h^(-p a) * f ((y-z.2)/√h) ∂(X z.1.toNNReal w : Measure ℝ)))

def mixRate (a : ℝ) := min (min 1 ((a-1)*ρ a (eigenvalue a))) (p a - eigenvalue a) / 6

lemma mixRate_eq (ha : a ∈ Ioo (1:ℝ) 2) : mixRate a = Gap.omegaStar a := by
  rw [mixRate,Gap.omegaStar,Gap.delta_eq ha,eigenvalue_eq ha]

lemma Z_memLp (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hh : 0 < h) (hf : Mix.Gaussian b 1 f)
    (z : ℝ × ℝ) (ht : 0 ≤ z.1) (Q : Measure Ω) [IsProbabilityMeasure Q] : MemLp (Z a X z h f) 2 Q := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  have hd := (Mix.local_test (a := a) hb (le_max_left 1 (1/b)) (le_max_right _ _)
    hf.1 zero_le_one hf.2 hh).hg
  have hm := Mix.regular_Z hu ht hd z.2
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all Q fun _ =>
    transform_bound (Mix.center_data hd z.2).nn _)

theorem mixing (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hb : 0 < b) :
    0 < mixRate a ∧ ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1/4 → ∀ ε ∈ Ioc (0:ℝ) 1,
      let Q := tilted P a ε u z
      (∫ w, weight a ε u z w ∂P) ∈
        Icc (c * ε^ρ a (eigenvalue a)) (C * ε^ρ a (eigenvalue a)) ∧
      IsProbabilityMeasure Q ∧
      (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, Mix.Gaussian b L f →
        (∫ w, 1 - Z a X z h f w ∂Q) ≤ C*L^(a-1)) ∧
      (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, Mix.Gaussian b 1 f → Mix.Gaussian b 1 g →
        |ProbabilityTheory.covariance (Z a X z h f) (Z a X z l g) Q| ≤ C*(h/l)^mixRate a) := by
  rw [mixRate_eq ha,eigenvalue_eq ha]
  obtain ⟨ho,c,hc,C,hC,he⟩ := Gap.mix ha hμ hb (((weakEquation_iff ha).mp S).extend.solution ha)
  refine ⟨ho,c,hc,C,hC,?_⟩
  filter_upwards [he] with z hz ht hx ε hε
  obtain ⟨h₀,hQ,h₁,h₂⟩ := hz ht (hx.trans (by norm_num)) ε hε
  refine ⟨h₀,hQ,h₁,?_⟩
  intro r l hr hl hL f g hf hg
  let Q := tilted P a ε u z
  let _ : IsProbabilityMeasure Q := hQ
  have hh := hε.1.trans_le hr
  have ht' := zero_le_one.trans ht.1
  rw [covariance_eq_sub (Z_memLp S ha hb hh hf z ht' Q) (Z_memLp S ha hb (hh.trans_le hl) hg z ht' Q)]
  exact h₂ _ _ hr hl hL f g hf hg

end StableHeat.Statement
