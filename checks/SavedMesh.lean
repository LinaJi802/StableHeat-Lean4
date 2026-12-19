import checks.SavedCost

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Geometric
variable {L : Track Ω} {H : ℝ → Set Ω} {G : Edges Ω} {k : ℝ}

lemma mesh_lower {F : Edges Ω} {p : ℝ → ℝ} (hst : s ≤ t)
    (h : ∀ l r, s ≤ l → l ≤ r → r ≤ t → Integrable (fun w => W w * F w l r) P ∧
      p r - p l ≤ ∫ w, W w * F w l r ∂P) (n) :
    Integrable (aggregate W F n s t) P ∧ p t - p s ≤ ∫ w, aggregate W F n s t w ∂P := by
  induction n generalizing s t with
  | zero => exact h _ _ le_rfl hst le_rfl
  | succ n ih =>
    have hp : s ≤ (s+t)/2 := by linarith
    have hq : (s+t)/2 ≤ t := by linarith
    obtain ⟨h₁,h₁'⟩ := ih hp (fun _ _ hl he hr => h _ _ hl he (hr.trans hq))
    obtain ⟨h₂,h₂'⟩ := ih hq (fun _ _ hl he hr => h _ _ (hp.trans hl) he hr)
    refine ⟨h₁.add h₂,?_⟩
    rw [show aggregate W F (n+1) s t = fun w =>
      aggregate W F n s ((s+t)/2) w + aggregate W F n ((s+t)/2) t w from rfl,
      integral_add h₁ h₂]
    exact le_trans (le_of_eq (by ring)) (add_le_add h₁' h₂')

lemma saved_mesh (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) (hn : ∀ w, 0 ≤ W w)
    (hH : Antitone H) (hA : ∀ r, MeasurableSet[ℱ r] (H r)) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hm : ∀ l r, s ≤ l → l ≤ r → r ≤ t → Measurable (fun w => G w l r))
    (hg : ∀ w l r, 0 ≤ G w l r)
    (hc : ∀ l ∈ Icc s t, ∀ᵐ w ∂P, w ∈ H l → total U V l w ≤ k)
    (hedge : ∀ l r, s ≤ l → l ≤ r → r ≤ t → ∀ᵐ w ∂P, w ∈ H l →
      costEdge U V w l r ≤ G w l r + K * excess (total U V) k r w) (n) :
    Integrable (aggregate W (saved (costEdge U V) G) n s t) P ∧
      retained P U V H W K k t - retained P U V H W K k s ≤
        ∫ w, aggregate W (saved (costEdge U V) G) n s t w ∂P := by
  refine mesh_lower hst (p := retained P U V H W K k) ?_ n
  intro l r hl he hr
  have hh := hw.later hl
  have h₀ := hs.trans hl
  have h₃ := hr.trans_lt ht
  refine ⟨saved_int h g h₀ he h₃ hh hn (hm l r hl he hr) (fun w => hg w l r),?_⟩
  have hu := recover_edge h g h₀ he h₃ hh hn (hA l) hk hK
    (hm _ _ hl he hr) (fun w => hg w l r) (hedge l r hl he hr)
  rw [cost_difference h g h₀ he h₃ (masked hh (hA l))] at hu
  have hv := mask_mono h g ⟨h₀.trans he,h₃⟩ (hh.later he) hn
    (ℱ.mono he _ (hA l)) (hA r) (hH he)
  have hi := mul_le_mul_of_nonneg_left (excess_edge (total_fair h g) h₀ he h₃ hh hn hk
    (hA l) (hc l ⟨hl,he.trans hr⟩)) hK
  unfold retained
  linarith only [hu,hv,hi]

end Details

end Manuscript

#print axioms Manuscript.Details.mesh_lower
#print axioms Manuscript.Details.saved_mesh

