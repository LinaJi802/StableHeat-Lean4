import checks.StoppedAugmentation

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

lemma real_sum {ι : Type*} {f : ι → ℝ} {d : ℝ} (hn : ∀ i, 0 ≤ f i)
    (hd : 0 ≤ d) (he : ENNReal.ofReal d = ∑' i, ENNReal.ofReal (f i)) :
    Summable f ∧ d = ∑' i, f i := by
  have hf := ENNReal.summable_toReal (he.symm.trans_ne ENNReal.ofReal_ne_top)
  simp_rw [ENNReal.toReal_ofReal (hn _)] at hf
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hf] at he
  exact ⟨hf,(ENNReal.ofReal_eq_ofReal_iff hd (tsum_nonneg hn)).mp he⟩

theorem summable_jumps (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (he : 0 < ε) (ht : t ∈ Ico (0:ℝ) T) :
    ∀ᵐ w ∂P, Summable (fun r : Ioc (0:ℝ) t => rayJump E T x ε X Y r w) ∧
      collected N (markedD E T x ε X Y u v) t w =
        ∑' r : Ioc (0:ℝ) t, rayJump E T x ε X Y r w := by
  filter_upwards [closed_sum hx hy ha E x he ht] with w hw
  exact real_sum (fun _ => jumpD_nn _ _ _ _ _) ENNReal.toReal_nonneg hw

theorem augmented_repr (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (he : 0 < ε) (ht : t ∈ Ico (0:ℝ) T) :
    ∀ᵐ w ∂P, augmented N E T x ε X Y u v t w = rayPsi E T x ε X Y t w +
      ∑' r : Ioc (0:ℝ) t, rayJump E T x ε X Y r w := by
  filter_upwards [summable_jumps hx hy ha E x he ht] with w hw
  rw [augmented,hw.2]

theorem stopped_expectation (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (he : 0 < ε)
    (ht : t ∈ Ico (0:ℝ) T) (n : ℕ) :
    let d := min t (theta T n)
    let Z := augmented N E T x ε X Y u v
    let F := rayPsi E T x ε X Y
    let b := startPsi E T x ε μ η
    (∫ w, ∑' r : Ioc (0:ℝ) d, rayJump E T x ε X Y r w ∂P) =
      (∫ w, Z d w ∂P) - (∫ w, F d w ∂P) ∧
    (∫ w, Z d w ∂P) - (∫ w, F d w ∂P) = b - (∫ w, F d w ∂P) ∧
    b - (∫ w, F d w ∂P) ≤ b := by
  have hd : min t (theta T n) ∈ Ico (0:ℝ) T :=
    ⟨le_min ht.1 (theta_mem (ht.1.trans_lt ht.2) n).1,lt_of_le_of_lt (min_le_left _ _) ht.2⟩
  have hi := (augmented_read hx hy ha E x he hd).2
  have hj : Integrable (rayPsi E T x ε X Y (min t (theta T n))) P :=
    gross_int (lifted_bright hx ha E T x he) (lifted_bright hy ha E T x he) hd
  dsimp only
  refine ⟨?_,by rw [augmented_value hx hy ha E x he hd],
    sub_le_self _ (integral_nonneg fun w => gross_nn _ _ _ w)⟩
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [augmented_repr hx hy ha E x he hd] with w hw
  rw [hw,add_sub_cancel_left]

end Details

end Manuscript

#print axioms Manuscript.Details.real_sum
#print axioms Manuscript.Details.summable_jumps
#print axioms Manuscript.Details.augmented_repr
#print axioms Manuscript.Details.stopped_expectation

