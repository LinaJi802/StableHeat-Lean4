import checks.TruncatedTerminal
import checks.RootProcess

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

/-- Pointwise control by an uncompensated amplitude, before any
integrability assumption on the mass has been made. -/
def Controlled (a : ℝ) (u : Density Ω) (f : ℝ → ℝ) (F : Poisson.Field Ω) : Prop :=
  ∀ w p, |F w p| ≤ |f p.2.1 * u p.1 w p.2.1 ^ (1/a) * p.2.2|

omit m in
lemma controlled (hd : 0 < d) :
    Controlled a u f (Manuscript.Mesh.cutoff a d f u) := by
  intro w p
  let x := u p.1 w p.2.1 ^ (1/a) * p.2.2
  rw [mul_assoc]
  change |f p.2.1 * max (x-d) 0| ≤ |f p.2.1 * x|
  rw [abs_mul,abs_mul,abs_of_nonneg (le_max_right _ (0:ℝ))]
  exact mul_le_mul_of_nonneg_left
    (max_le ((sub_le_self x hd.le).trans (le_abs_self x)) (abs_nonneg x)) (abs_nonneg _)

omit m in
lemma Controlled.segment (hc : Controlled a u f F) (w : Ω) (p : Mark) :
    toll (segmentField F s t w p) ≤ toll (source a u f s t w p) := by
  apply κ_mono (abs_nonneg _)
  unfold segmentField source shape
  split
  · exact hc w p
  exact le_rfl

omit m in
lemma Controlled.stop (hc : Controlled a u f F) (w : Ω) (p : Mark) :
    toll (held F σ s t w p) ≤ toll (integrand a u f σ s t w p) := by
  rw [stopped_mask,held]
  split
  · exact hc.segment w p
  exact le_rfl

lemma Controlled.integrable (hc : Controlled a u f F)
    (hk : Known ℱ F) (H : Paper.Process P ℱ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Test f) (hl : Localization P ℱ X τ) (n : ℕ) (hs : 0 ≤ s) (t : ℝ) :
    Integrable (fun q => toll (uncurry (held F (τ n) s t) q)) (P.prod (intensity a)) := by
  refine (H.stopped_integrable ha hs t hf hl n).mono'
    (toll_cont.measurable.comp (held_known hk (hl.stopping n)).meas).aestronglyMeasurable ?_
  exact ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (toll_nn _)]
    exact hc.stop q.1 q.2

end StableHeat.Truncated

#print axioms StableHeat.Truncated.controlled
#print axioms StableHeat.Truncated.Controlled.segment
#print axioms StableHeat.Truncated.Controlled.stop
#print axioms StableHeat.Truncated.Controlled.integrable

