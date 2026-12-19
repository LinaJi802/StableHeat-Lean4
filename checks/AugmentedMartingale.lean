import checks.AugmentedValue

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

def startPsi (E : Geometric.Ground a) (T x ε : ℝ) (μ η : State) :=
  psi (rayStart E T x μ+ε) (rayStart E T x η+ε)

theorem augmented_martingale (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (T x : ℝ) (he : 0 < ε) :
    Martingale (fun j : Ico (0:ℝ) T => augmented N E T x ε X Y u v j.val)
      (rayFiltration ℱ T) P := by
  constructor
  · intro i
    exact (augmented_read hx hy ha E x he i.property).1.stronglyMeasurable
  intro i j h
  have hi := augmented_read hx hy ha E x he i.property
  have hj := augmented_read hx hy ha E x he j.property
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i.val) hj.2
    (fun _ _ _ => hi.2.integrableOn)
    (fun _ hA _ => augmented_event hx hy ha E x he i.property.1 h j.property.2 hA)
    hi.1.aestronglyMeasurable).symm

lemma at_zero (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) (he : 0 < ε) :
    ∀ᵐ w ∂P, augmented N E T x ε X Y u v 0 w = startPsi E T x ε μ η := by
  filter_upwards [ray_initial hx E T x,ray_initial hy E T x,
    (single_ray_total hx hy ha E x he ⟨le_rfl,hT⟩).1] with w h g hi
  have hc : collected N (markedD E T x ε X Y u v) 0 w = 0 := by
    have hj := hi.total le_rfl le_rfl le_rfl
    simp only [Quadratic.move,sub_self,ENNReal.ofReal_zero] at hj
    rw [collected,← hj,ENNReal.toReal_zero]
  have hp : 0 ≤ rayStart E T x μ+ε :=
    add_nonneg (mixed_nn (ray_data ha E x hT).2 _ _) he.le
  rw [augmented,hc,add_zero,rayPsi,gross,lifted,lifted,h.1,g.1,startPsi,psi_eq hp]

theorem augmented_value (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (he : 0 < ε) (ht : t ∈ Ico (0:ℝ) T) :
    (∫ w, augmented N E T x ε X Y u v t w ∂P) = startPsi E T x ε μ η := by
  have hh := augmented_event hx hy ha E x he le_rfl ht.1 ht.2 MeasurableSet.univ
  rw [Measure.restrict_univ] at hh
  rw [← hh,integral_congr_ae (at_zero hx hy ha E x (ht.1.trans_lt ht.2) he)]
  simp

theorem closed_sum (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (he : 0 < ε) (ht : t ∈ Ico (0:ℝ) T) :
    ∀ᵐ w ∂P, ENNReal.ofReal (collected N (markedD E T x ε X Y u v) t w) =
      sumJumps E T x ε X Y (Ioc 0 t) w := by
  filter_upwards [all_times hx hy ha E x (ht.1.trans ht.2.le),
    (single_ray_total hx hy ha E x he ht).1] with w hh hc
  exact (hc.ofReal le_rfl).trans (hh ε he.le _ fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩)

end Details

end Manuscript

#print axioms Manuscript.Details.augmented_martingale
#print axioms Manuscript.Details.at_zero
#print axioms Manuscript.Details.augmented_value
#print axioms Manuscript.Details.closed_sum

