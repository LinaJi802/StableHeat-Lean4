import checks.FixedJumpPredictable

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}
open Growth.Sampling Growth.Sampling.Quadratic
variable (q : Jump.Tune)

lemma score_shift_bound (T r x D A : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    |Physical.omega T r x * (q.φ (D+(b-d)) (A+(b+d)) - q.φ D A)| ≤ 3*(b+d) := by
  rw [abs_mul,abs_of_pos (Physical.omega_pos _ _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Physical.omega_le _ _ _)).trans ?_
  have he := q.lip D (D+(b-d)) hA (add_nonneg hA (add_nonneg hb hd))
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg (add_nonneg hb hd)] at he
  linarith only [he,Physical.sub_sum hb hd]

omit [IsProbabilityMeasure P] in
lemma fixed_jump_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (T) (hh : 0 < h) (x) (he : 0 ≤ ε) (w : Ω) (r y : ℝ) (hb : 0 ≤ b) :
    |fixedJump q a T h x ε X Y u v (w,r,y,b)| ≤
      linearField (staticInput a h x 3 u v) w (r,y,b) := by
  have hZ (Z : SPDE.Path Ω) :
      0 ≤ priorHeat (fun _ => h) x Z (w,r,y,b) := M_nn hh x (preState Z (r,w))
  have hk := (Jump.heat_pos hh x y).le
  have hu : 0 ≤ markHeat a (fun _ => h) x u (w,r,y,b) :=
    mul_nonneg (mul_nonneg hk (root_nonneg _ (hx.nonneg r w y))) hb
  have hv : 0 ≤ markHeat a (fun _ => h) x v (w,r,y,b) :=
    mul_nonneg (mul_nonneg hk (root_nonneg _ (hy.nonneg r w y))) hb
  unfold fixedJump
  dsimp only
  refine (score_shift_bound q _ _ _ _ _ (add_nonneg (add_nonneg (hZ X) (hZ Y)) he) hu hv).trans_eq ?_
  change 3*((heatTest h x y*root a (u r w y))*b + (heatTest h x y*root a (v r w y))*b) =
    3*(heatTest h x y*(root a (u r w y)+root a (v r w y)))*b
  ring

omit [IsProbabilityMeasure P] in
lemma fixed_control (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (T) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    Poisson.Controlled P a T (curry (fixedJump q a T h x ε X Y u v)) (staticInput a h x 3 u v) := by
  have hk : ∀ᵐ p ∂(volume : Measure ℝ).prod (nu a), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae hk
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp _
  exact (fixed_jump_bound q hx hy T hh x he _ _ _ (le_of_lt hp)).trans (le_abs_self _)

end Details

end Manuscript

#print axioms Manuscript.Details.score_shift_bound
#print axioms Manuscript.Details.fixed_jump_bound
#print axioms Manuscript.Details.fixed_control

