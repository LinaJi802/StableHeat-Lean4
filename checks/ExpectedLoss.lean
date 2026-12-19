import checks.PositiveMean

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

def priced (P : Measure Ω) (U V : Track Ω) (W : Ω → ℝ) (s : ℝ) :=
  ∫ w, W w * gross U V s w ∂P

theorem expected_loss (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W) :
    Integrable (fun w => W w * costEdge U V w s t) P ∧
    (∫ w, W w * costEdge U V w s t ∂P) = priced P U V W s - priced P U V W t := by
  have hl : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hr : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  let f (U V : Track Ω) (r : ℝ) := fun w => W w * (Geometric.slope (U s w) (V s w) * U r w)
  let G (r : ℝ) := fun w => W w * gross U V r w
  have hh : (fun w => W w * costEdge U V w s t) =
      fun w => (f U V t w + f V U t w) - G t w := by
    funext w
    rw [costEdge,gap_eq (h.pos _ hl w) (g.pos _ hl w) (h.nonneg _ hr w) (g.nonneg _ hr w)]
    simp only [G,gross,f,mul_sub,mul_add]
  have hk : (fun w => f U V s w + f V U s w) = G s := by
    funext w
    simp only [G,gross,f,← mul_add,slope_sum (h.pos _ hl w) (g.pos _ hl w)]
  have h₁ := charged h g hs hst ht hw
  have h₂ := charged g h hs hst ht hw
  have h₃ := hw.prod_int (gross_int h g hr)
  rw [hh]
  refine ⟨(h₁.1.add h₂.1).sub h₃,?_⟩
  have hh' : Integrable (fun w => f U V t w + f V U t w) P := h₁.1.add h₂.1
  rw [integral_sub hh' (show Integrable (G t) P from h₃)]
  unfold f
  rw [integral_add h₁.1 h₂.1,
    h₁.2,h₂.2,← integral_add (hw.prod_int (reserved h g hl)) (hw.prod_int (reserved g h hl))]
  change (∫ w, f U V s w + f V U s w ∂P) - (∫ w, G t w ∂P) = _
  rw [hk]
  rfl

variable {F : Edges Ω} {p : ℝ → ℝ}

theorem mesh_bound (hs : 0 ≤ s) (hst : s ≤ t)
    (h₁ : ∀ l r, s ≤ l → l ≤ r → r ≤ t → Integrable (fun w => W w * F w l r) P)
    (h₂ : ∀ l r, s ≤ l → l ≤ r → r ≤ t →
      (∫ w, W w * F w l r ∂P) ≤ p l - p r) (n) :
    Integrable (aggregate W F n s t) P ∧ (∫ w, aggregate W F n s t w ∂P) ≤ p s - p t := by
  induction n generalizing s t with
  | zero => exact ⟨h₁ _ _ le_rfl hst le_rfl,h₂ _ _ le_rfl hst le_rfl⟩
  | succ n ih =>
    have hp : s ≤ (s+t)/2 := by linarith
    have hq : (s+t)/2 ≤ t := by linarith
    obtain ⟨h,h'⟩ := ih hs hp (fun _ _ hl he hr => h₁ _ _ hl he (hr.trans hq))
      (fun _ _ hl he hr => h₂ _ _ hl he (hr.trans hq))
    obtain ⟨g,g'⟩ := ih (hs.trans hp) hq (fun _ _ hl he hr => h₁ _ _ (hp.trans hl) he hr)
      (fun _ _ hl he hr => h₂ _ _ (hp.trans hl) he hr)
    refine ⟨h.add g,?_⟩
    rw [show aggregate W F (n+1) s t = fun w =>
      aggregate W F n s ((s+t)/2) w + aggregate W F n ((s+t)/2) t w from rfl,integral_add h g]
    exact (add_le_add h' g').trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.expected_loss
#print axioms Manuscript.Details.mesh_bound

