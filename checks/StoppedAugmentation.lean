import checks.AugmentedMartingale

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

def theta (T : ℝ) (n : ℕ) := max 0 (T - mesh n)

lemma theta_mem (hT : 0 < T) (n) : theta T n ∈ Ico (0:ℝ) T :=
  ⟨le_max_left _ _,max_lt hT (sub_lt_self _ (mesh_pos _))⟩

lemma theta_mono (T) : Monotone (theta T) := by
  intro i j hij
  apply max_le_max le_rfl
  apply sub_le_sub_left
  unfold mesh
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma theta_limit (hT : 0 < T) : Tendsto (theta T) atTop (𝓝 T) := by
  have he := (tendsto_const_nhds (x := (0:ℝ))).max
    ((mesh_limit.mono_right nhdsWithin_le_nhds).const_sub T)
  rw [sub_zero,max_eq_right hT.le] at he
  exact he

lemma theta_stop (ℱ : Filtration ℝ m) (T : ℝ) (n) :
    IsStoppingTime ℱ (fun _ => (theta T n : WithTop ℝ)) := isStoppingTime_const _ _

lemma theta_eventually (hT : 0 < T) (ht : t < T) :
    ∀ᶠ n in atTop, min t (theta T n) = t :=
  ((theta_limit hT).eventually (le_mem_nhds ht)).mono fun _ h => min_eq_left h

theorem stopped_augmented (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T)
    (he : 0 < ε) (n : ℕ) :
    Martingale (fun j : Ico (0:ℝ) T => augmented N E T x ε X Y u v (min j.val (theta T n)))
      (rayFiltration ℱ T) P := by
  have hk := theta_mem hT n
  have hh (i : Ico (0:ℝ) T) : min i.val (theta T n) ∈ Ico (0:ℝ) T :=
    ⟨le_min i.property.1 hk.1,lt_of_le_of_lt (min_le_left _ _) i.property.2⟩
  constructor
  · intro i
    exact (((augmented_read hx hy ha E x he (hh i)).1).mono
      (ℱ.mono (min_le_left _ _)) le_rfl).stronglyMeasurable
  intro i j hij
  change P[augmented N E T x ε X Y u v (min j.val (theta T n)) | ℱ i.val] =ᵐ[P]
    augmented N E T x ε X Y u v (min i.val (theta T n))
  rcases le_total i.val (theta T n) with h|h
  · rw [min_eq_left h]
    have hi := augmented_read hx hy ha E x he i.property
    have hj := augmented_read hx hy ha E x he (hh j)
    have hle : i.val ≤ min j.val (theta T n) := le_min hij h
    exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i.val) hj.2
      (fun _ _ _ => hi.2.integrableOn)
      (fun _ hA _ => augmented_event hx hy ha E x he i.property.1 hle (hh j).2 hA)
      hi.1.aestronglyMeasurable).symm
  rw [min_eq_right h,min_eq_right (h.trans hij)]
  have hi := augmented_read hx hy ha E x he hk
  rw [condExp_of_stronglyMeasurable (ℱ.le _) (hi.1.mono (ℱ.mono h) le_rfl).stronglyMeasurable hi.2]

end Details

end Manuscript

#print axioms Manuscript.Details.theta_mem
#print axioms Manuscript.Details.theta_mono
#print axioms Manuscript.Details.theta_limit
#print axioms Manuscript.Details.theta_stop
#print axioms Manuscript.Details.stopped_augmented

