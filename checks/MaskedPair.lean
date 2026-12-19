import checks.EdgeEstimate
import checks.ComparisonLoss

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}

def safe (X Y : SPDE.Path Ω) (n : ℕ) (l : ℝ) : Set Ω :=
  {w | (l : WithTop ℝ) < massTime X Y n w}

omit m in
lemma safe_anti (X Y : SPDE.Path Ω) (n : ℕ) : Antitone (safe X Y n) :=
  fun _ _ hl _ h => lt_of_le_of_lt (WithTop.coe_le_coe.mpr hl) h

omit [IsProbabilityMeasure P] in
lemma safe_meas (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (n : ℕ) (r : ℝ) : MeasurableSet[ℱ r] (safe X Y n r) := by
  simpa only [safe,Set.compl_ofPred,not_le] using ((mass_stopping hx hy n) r).compl

omit [IsProbabilityMeasure P] in
lemma safe_cap (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (n : ℕ) (hl : 0 ≤ l) : ∀ᵐ w ∂P, w ∈ safe X Y n l →
      mass (X l w) ≤ n ∧ mass (Y l w) ≤ n := by
  filter_upwards [ae_mass_exit hx hy] with w hw hs
  change (l : WithTop ℝ) < massTime X Y n w at hs
  rw [hw.1 n] at hs
  have h : jointMass X Y l w ≤ (n:ℝ) := by
    by_contra! hn
    exact hs.not_ge (csInf_le (exceed_lower _ _ _ _) ⟨l,rfl,hl,hn⟩)
  exact ⟨(le_add_of_nonneg_right (mass_nn _)).trans h,(le_add_of_nonneg_left (mass_nn _)).trans h⟩

lemma test_bound (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (ht : t < T) :
    ∃ C ≥ 0, ∀ l ≤ t, ∀ μ, SPDE.eval μ (rayW E T x l) ≤ C*mass μ := by
  obtain ⟨C,hC,hb⟩ := (inputs_direct ha E (sub_pos.mpr ht) x).snd.base.bound
  refine ⟨C,hC,fun l hl μ => (le_abs_self _).trans (bound_eval μ ?_)⟩
  intro y
  specialize hb (t-l) y
  rw [offset,max_eq_left (sub_nonneg.mpr hl),show t-l+(T-t)=T-l by ring] at hb
  exact hb

omit [IsProbabilityMeasure P] in
lemma safe_test (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (ht : t < T) (n : ℕ) :
    ∃ B ≥ 0, ∀ l ∈ Icc (0:ℝ) t, ∀ᵐ w ∂P, w ∈ safe X Y n l →
      tested E T x X l w ≤ B ∧ tested E T x Y l w ≤ B := by
  obtain ⟨C,hC,h⟩ := test_bound ha E x ht
  refine ⟨C*n,by positivity,fun l hl => ?_⟩
  filter_upwards [safe_cap hx hy n hl.1] with w hw h₀
  exact ⟨(h l hl.2 _).trans (mul_le_mul_of_nonneg_left (hw h₀).1 hC),
    (h l hl.2 _).trans (mul_le_mul_of_nonneg_left (hw h₀).2 hC)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.safe_anti
#print axioms Manuscript.Details.safe_meas
#print axioms Manuscript.Details.safe_cap
#print axioms Manuscript.Details.test_bound
#print axioms Manuscript.Details.safe_test
