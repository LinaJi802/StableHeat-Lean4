import StableHeat.Cloud.Past

/-! Compensation on the canonical space for absolutely integrable
predictable integrands. No stochastic integral existence theorem
is needed for this step. -/
noncomputable section
namespace StableHeat.Cloud
open Set Filter Topology MeasureTheory Real Function
variable {a s t : ℝ} {F G : World → Mark → ℝ} {A : Set World}

def coins (a : ℝ) := (base a).prod (intensity a)
instance (a : ℝ) : SigmaFinite (coins a) := by unfold coins; infer_instance

structure Aware (a : ℝ) (F : World → Mark → ℝ) : Prop where
  meas : Measurable (uncurry F)
  early : ∀ ω p q, p.1 ≤ q.1 → F (mark a ω q) p = F ω p
  int : Integrable (uncurry F) (coins a)

def sumN (F : World → Mark → ℝ) (ω : World) := ∫ p, F ω p ∂N ω
def price (a : ℝ) (F : World → Mark → ℝ) (ω : World) := ∫ p, F ω p ∂intensity a
def centered (a : ℝ) (F : World → Mark → ℝ) (ω : World) := sumN F ω - price a F ω

namespace Aware

lemma compensation (h : Aware a F) :
    (∀ᵐ ω ∂base a, Integrable (F ω) (N ω)) ∧
    Integrable (sumN F) (base a) ∧
    (∫ ω, sumN F ω ∂base a) = ∫ ω, price a F ω ∂base a := by
  have he : (fun p : World × Mark => F (add (intensity a) p.1 p.2) p.2) = uncurry F :=
    funext fun p => h.early _ _ _ le_rfl
  have hi : Integrable (fun p : World × Mark => F (add (intensity a) p.1 p.2) p.2) (coins a) :=
    he.symm ▸ h.int
  obtain ⟨hu,hv,hw⟩ := integral_transfer (intensity a) h.meas hi
  rw [he,integral_prod _ h.int] at hw
  exact ⟨hu,hv,hw⟩

lemma price_int (h : Aware a F) : Integrable (price a F) (base a) :=
  h.int.integral_prod_left
lemma centered_int (h : Aware a F) : Integrable (centered a F) (base a) :=
  h.compensation.2.1.sub h.price_int
lemma centered_mean (h : Aware a F) : ∫ ω, centered a F ω ∂base a = 0 := by
  unfold centered
  rw [integral_sub h.compensation.2.1 h.price_int,h.compensation.2.2,sub_self]

lemma centered_meas (h : Aware a F) : Measurable (centered a F) :=
  (mreal measurable_id' h.meas).sub h.meas.stronglyMeasurable.integral_prod_right'.measurable

lemma sub (h : Aware a F) (k : Aware a G) :
    Aware a (fun ω p => F ω p - G ω p) :=
  ⟨h.meas.sub k.meas,fun ω p q he => by rw [h.early _ _ q he,k.early _ _ q he],h.int.sub k.int⟩

lemma centered_sub (h : Aware a F) (k : Aware a G) :
    centered a (fun ω p => F ω p - G ω p) =ᵐ[base a] fun ω => centered a F ω - centered a G ω := by
  have hu : ∀ᵐ ω ∂base a, Integrable (F ω) (intensity a) := h.int.prod_right_ae
  have hv : ∀ᵐ ω ∂base a, Integrable (G ω) (intensity a) := k.int.prod_right_ae
  filter_upwards [h.compensation.1,k.compensation.1,hu,hv] with ω h₁ h₂ h₃ h₄
  simp only [centered,sumN,price,integral_sub h₁ h₂,integral_sub h₃ h₄]
  ring

lemma conditional (h : Aware a F) (ht : ∀ ω p, p.1 ≤ s → F ω p = 0)
    (hA : MeasurableSet[flow a s] A) :
    ∫ ω in A, centered a F ω ∂base a = 0 := by
  classical
  let G := fun ω p => if ω ∈ A then F ω p else 0
  have e : uncurry G = (Prod.fst ⁻¹' A).indicator (uncurry F) := by
    ext p; simp [G,uncurry,indicator_apply]
  have hB := (flow a).le _ _ hA
  have hg : Aware a G := by
    refine ⟨by rw [e]; exact h.meas.indicator (measurable_fst hB),?_,
      by rw [e]; exact h.int.indicator (measurable_fst hB)⟩
    intro ω p q hq
    rcases le_or_gt p.1 s with hp|hp
    · simp [G,ht _ p hp]
    · simp only [G,hA.2 ω q (hp.trans_le hq),h.early _ _ q hq]
  have he : centered a G = A.indicator (centered a F) := by
    ext ω
    by_cases hw : ω ∈ A <;> simp [G,centered,sumN,price,hw]
  rw [← integral_indicator hB,← he,hg.centered_mean]

end Aware
end StableHeat.Cloud
