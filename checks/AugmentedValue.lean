import checks.CollectedLoss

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
open SPDE.Dynkin Grid

def rayPsi (E : Geometric.Ground a) (T x ε : ℝ) (X Y : SPDE.Path Ω) :=
  gross (lifted E T x ε X) (lifted E T x ε Y)

def augmented (N : Noise a P ℱ) (E : Geometric.Ground a) (T x ε : ℝ)
    (X Y : SPDE.Path Ω) (u v : SPDE.Density Ω) (t : ℝ) (w : Ω) :=
  rayPsi E T x ε X Y t w + collected N (markedD E T x ε X Y u v) t w

lemma single_ray_charge (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (ht : t ∈ Ico (0:ℝ) T) :
    Integrable (markedD E T x ε X Y u v) (roll P a 0 t) := by
  have hh := (ray_balance hx hy ha E x he le_rfl ht.1 ht.2 (Weight.const ℱ P 0 1)
    (fun _ => zero_le_one)).1
  simpa only [one_mul] using hh

lemma single_ray_total (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (ht : t ∈ Ico (0:ℝ) T) :
    (∀ᵐ w ∂P, FiniteTotal N (markedD E T x ε X Y u v) t w) ∧
    Integrable (collected N (markedD E T x ε X Y u v) t) P :=
  collection_int ht.1 (markedD_meas hx hy ha E T x ε) (fun _ => gap_nn _ _ _ _)
    (single_ray_charge hx hy ha E x he ht) N

lemma augmented_read (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (ht : t ∈ Ico (0:ℝ) T) :
    Measurable[ℱ t] (augmented N E T x ε X Y u v t) ∧
      Integrable (augmented N E T x ε X Y u v t) P := by
  have h := lifted_bright hx ha E T x he
  have g := lifted_bright hy ha E T x he
  exact ⟨((h.read _ ht).sqrt.mul (g.read _ ht).sqrt).add
    (receipts_meas N (markedD_meas hx hy ha E T x ε) t).ennreal_toReal,
    (gross_int h g ht).add (single_ray_total hx hy ha E x he ht).2⟩

omit [IsProbabilityMeasure P] in
lemma priced_indicator {U V : Track Ω} (hA : MeasurableSet A) (r : ℝ) :
    priced P U V (A.indicator fun _ => 1) r = ∫ w in A, gross U V r w ∂P := by
  rw [priced,← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun w => by by_cases h : w ∈ A <;> simp [h])

lemma augmented_event (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, augmented N E T x ε X Y u v s w ∂P) =
      ∫ w in A, augmented N E T x ε X Y u v t w ∂P := by
  have hr : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  have hl : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hc := collection_mean hs hst (markedD_meas hx hy ha E T x ε)
    (fun _ => gap_nn _ _ _ _) (single_ray_charge hx hy ha E x he hr) N hA
  have hh := (ray_balance hx hy ha E x he hs hst ht (indicator_weight P hA)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)).2
  rw [hh,priced_indicator (ℱ.le _ _ hA),priced_indicator (ℱ.le _ _ hA)] at hc
  have hp r (hr : r ∈ Ico (0:ℝ) T) : Integrable (rayPsi E T x ε X Y r) P :=
    gross_int (lifted_bright hx ha E T x he) (lifted_bright hy ha E T x he) hr
  unfold augmented
  rw [integral_add (hp s hl).integrableOn (single_ray_total hx hy ha E x he hl).2.integrableOn,
    integral_add (hp t hr).integrableOn (single_ray_total hx hy ha E x he hr).2.integrableOn]
  unfold rayPsi
  linarith only [hc]

end Details

end Manuscript

#print axioms Manuscript.Details.single_ray_charge
#print axioms Manuscript.Details.single_ray_total
#print axioms Manuscript.Details.augmented_read
#print axioms Manuscript.Details.augmented_event

