import checks.UniformComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

open StableHeat.Linear
variable {c' : ℝ}

theorem transported (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hc' : c' ∈ Ioo (0:ℝ) 4) :
    ∃ M > 0, ∀ s > 0, ∀ η ≥ 0, ∀ H : ℝ, H = s+η → ∀ L : ℝ, c ≤ L * H^γ a →
    ∀ D : ℝ, ∀ u : SpaceTime, ∀ h : ClassicalHeat s u,
    (∀ r ≥ s, ∀ x, 0 ≤ u r x) → UpperOnStrips s u →
    (∀ r > s, ∀ x, h.residual r x ≤ -(a*pointV a L (r+η) x^(a-1)*u r x)) →
    (∀ x, u s x ≤ D*H^(-p a)*exp (-(x^2)/(c'*H))) →
    ∀ t ≥ s, ∀ x, |u t x| ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-Lambda a-1/2) := by
  let d := min (1/c') (1/3)
  have hd : d ∈ Ioc (1/4:ℝ) (1/2) :=
    ⟨lt_min (width hc') (by norm_num),(min_le_right _ _).trans (by norm_num)⟩
  obtain ⟨M,hM,hm⟩ := by_comparison ha hc hd
  refine ⟨M,hM,fun s hs η hη H he L hL D u h hn hb hu hi t ht x => ?_⟩
  have hH : 0 < H := he.symm ▸ add_pos_of_pos_of_nonneg hs hη
  have hD : 0 ≤ D := by
    have h₁ := (hn s le_rfl 0).trans (hi 0)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h₁ (exp_pos _))
      (rpow_pos_of_pos hH _)
  have hl := nonneg_of_mul_nonneg_left (hc.le.trans hL) (rpow_pos_of_pos hH _)
  have h₀ : 1 ≤ (t+η)/H := (one_le_div hH).mpr (by linarith only [he,ht])
  rw [abs_of_nonneg (hn t ht x),show -Lambda a-1/2 = -(Lambda a+1/2) by ring]
  refine undo hH (add_pos_of_pos_of_nonneg (hs.trans_le ht) hη) M x ?_
  have hv : Perturbed a (L*H^γ a) (scaled a H η u) :=
    ⟨scale a hH he h,fun _ hr => scaled_nn a hH he hn hr,scale_bound a hH he hb,
      fun _ hr => scale_sub ha hH he hl h hu hr⟩
  exact hm _ hL _ hD _ hv (scale_initial hH he hc'.1 (min_le_left _ _) hD hi) _ h₀ _

end LinearEstimate

open StableHeat


/-- Lemma 2.4 by comparison with the solution of the equality. -/
theorem lemma24_by_comparison : Lemma24 := by
  intro a ha c hc c' hc'
  obtain ⟨C,hC,hl⟩ := LinearEstimate.transported ha hc hc'
  refine ⟨C,hC,?_⟩
  intro s hs η hη H hH L hL V hV D Z X XX T hZ hd hn hb hr hi t ht
  have hP : 0 < H := by rw [hH]; exact add_pos_of_pos_of_nonneg hs hη
  have hL' : 0 ≤ L := nonneg_of_mul_nonneg_left (hc.le.trans hL) (rpow_pos_of_pos hP _)
  have he := (positive_point ha L hL').2.2 V hV
  let h : Heat.ClassicalHeat s Z := ⟨X,XX,T,hZ,fun r h x => (hd r h x).1,
    fun r h x => (hd r h x).2.1,fun r h x => (hd r h x).2.2⟩
  have hm := hl s hs η hη H hH L hL D Z h hn hb (fun r h' x => by
    change T r x - 1/2*XX r x ≤ _
    have hv := hr r h' x
    rw [he _ (add_pos_of_pos_of_nonneg (hs.trans h') hη)] at hv
    linarith only [hv]) hi t ht
  rw [Projection.raw_rho ha,Projection.raw_lambda ha]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  exact hm x

end Manuscript

#print axioms Manuscript.lemma24_by_comparison


#print axioms Manuscript.LinearEstimate.transported

