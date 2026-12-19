import checks.OrderAtMark

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
open Joint Counting
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ms} {R : Counting.Rain a P ℱ}
  {X Y : SPDE.Path Ω} {v₁ v₂ : SPDE.Density Ω} {f : ℝ → ℝ}

lemma Together.state_order (H : Together a d F μ η ω) (ho : (μ : Measure ℝ) ≤ η) (ht : 0 ≤ t) :
    (state a d μ t ω : Measure ℝ) ≤ state a d η t ω := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,state_zero,state_zero]
    exact ho
  let n := lookup a d F μ ω t
  have hs := clock_nonneg a d F μ ω n
  have hu := lookup_start a d F μ ω h
  by_cases he : (entry a d F μ ω n).1 = t
  · have hi := hu.trans_eq he.symm
    have hh := H.induct ho (n+1)
    have ht : clock a d F μ ω (n+1) = t := (congrArg Prod.fst (cursor_next hi)).trans he
    rwa [ht] at hh
  have hx := H.left.upto he
  have hy := hx
  rw [H.common] at hy
  rw [state_between H.left.ok H.left.ha H.left.hd hs hu.le hx,
    state_between H.right.ok H.right.ha H.right.hd hs hu.le hy,trim_first,trim_first]
  exact first_order _ _ _ (H.induct ho n)

lemma Together.density_order (H : Together a d F μ η ω) (ho : (μ : Measure ℝ) ≤ η)
    (ht : 0 < t) (x) : density a d μ t ω x ≤ density a d η t ω x := by
  have hx := H.left.gap t
  have hy := hx
  rw [H.common] at hy
  have hs := clock_nonneg a d F μ ω (lookup a d F μ ω t)
  have hu := lookup_start a d F μ ω ht
  have hl := hx.flow_eq H.left.ok H.left.ha H.left.hd hs hu x
  have hr := hy.flow_eq H.right.ok H.right.ha H.right.hd hs hu x
  refine ENNReal.toReal_mono (H.right.ok.finite_limit H.right.ha H.right.hd t x) ?_
  rw [← hl,← hr]
  exact seed_mono (H.induct ho _) a d _ _

/-- Comparison by induction on the union of the two lists of marks. -/
theorem merged_comparison (h : Good a d μ ω) (k : Good a d η ω)
    (ha : 0 < a) (hd : 0 ≤ d) (ho : (μ : Measure ℝ) ≤ η) :
    (∀ n, entry a d (jointList a d μ η ω) μ ω n = entry a d (jointList a d μ η ω) η ω n) ∧
    (∀ t ≥ 0, (state a d μ t ω : Measure ℝ) ≤ state a d η t ω) ∧
    ∀ t > 0, ∀ x, density a d μ t ω x ≤ density a d η t ω x := by
  have H := joined h k ha hd
  exact ⟨fun n => H.entries (H.clocks n),fun _ ht => H.state_order ho ht,
    fun _ ht => H.density_order ho ht⟩

lemma count_order (R : Counting.Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hf : MeasurableSet F) (hF : intensity a F < ∞) (ho : (μ : Measure ℝ) ≤ η) :
    ∀ᵐ w ∂P, ∀ t ≥ 0, (countPath R F μ d t w : Measure ℝ) ≤ countPath R F η d t w := by
  filter_upwards [R.config_law.quasiMeasurePreserving.ae (run_ae ha hd μ hf hF),
    R.config_law.quasiMeasurePreserving.ae (run_ae ha hd η hf hF)] with w h k t ht
  rw [countPath,countPath,h.byCounts_eq ht,k.byCounts_eq ht]
  exact (merged_comparison h.ok k.ok h.ha h.hd ho).2.1 t ht

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Together.state_order
#print axioms Manuscript.Details.FindMark.Together.density_order
#print axioms Manuscript.Details.FindMark.merged_comparison
#print axioms Manuscript.Details.FindMark.count_order

