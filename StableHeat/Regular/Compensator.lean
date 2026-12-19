import StableHeat.Regular.Cost
import StableHeat.Cloud.Compensated

/-! The compensator equals the killing term, also for a moving test. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

open Function
variable {B : ℝ}

lemma reward_aware (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hm : Measurable (uncurry F)) (hB : ∀ r x, |F r x| ≤ B) :
    Aware a (reward a d μ s t F) := by
  refine ⟨mreward a d μ s t hm,?_,reward_int ha hd μ hs hst hm hB⟩
  intro ω p q h
  simp only [reward,size,bill,pay,limit_before a d μ ω _ _ q h]

lemma integrate_size (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ω r x) :
    (∫ z, size a d μ ω (r,x,z) ∂nu a) = kill a d * density a d μ r ω x :=
  (integral_congr_ae ((ae_pos a).mono fun z hz =>
    size_eq (zero_lt_one.trans ha.1) hd.le μ ω (r,x,z) hz)).trans
    (mean_real ha hd (density_nn a d μ r ω x)).2

lemma compensation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hm : Measurable (uncurry F)) (hB : ∀ r x, |F r x| ≤ B) :
    ∀ᵐ ω ∂base a, IntegrableOn (fun r => kill a d * eval (state a d μ r ω) (F r)) (Ioc s t) ∧
      price a (reward a d μ s t F) ω =
      ∫ r in Ioc s t, kill a d * eval (state a d μ r ω) (F r) := by
  have hi : ∀ᵐ ω ∂base a, Integrable (reward a d μ s t F ω) (intensity a) :=
    (reward_int ha hd μ hs hst hm hB).prod_right_ae
  filter_upwards [hi,Measure.ae_ae_of_ae_prod (represents ha hd μ)] with ω hω hw
  let K := fun r => kill a d * eval (state a d μ r ω) (F r)
  let R := reward a d μ s t F ω
  change Integrable R ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) at hω
  have he : (fun r => ∫ q, R (r,q) ∂volume.prod (nu a)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc s t).indicator K := by
    filter_upwards [hω.prod_right_ae,hw] with r hr he
    rw [integral_prod _ hr]
    by_cases hu : r ∈ Ioc s t
    · rw [indicator_of_mem hu]
      have hv : Represents (state a d μ r ω) (density a d μ r ω) :=
        ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,he⟩
      rw [show K r = _ from congrArg (kill a d * ·) (hv.eval (F r)),pair,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [R,reward,ite_eq_left hu,integral_mul_const,integrate_size ha hd,mul_assoc]
    · simp [R,reward,hu]
  have hsub : Ioc s t ⊆ Ioi 0 := fun _ h => hs.trans_lt h.1
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mp
    (hω.integral_prod_left.congr he)
  rw [IntegrableOn,Measure.restrict_restrict_of_subset hsub] at hi'
  refine ⟨hi',?_⟩
  unfold price
  refine (integral_prod _ hω).trans ((integral_congr_ae he).trans ?_)
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hsub]

end StableHeat.Cut
