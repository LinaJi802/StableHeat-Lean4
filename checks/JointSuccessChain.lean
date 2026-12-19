import checks.ReturnToSecondMark

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def pauseFactor (H : Target) (i : ℕ) := 8/(3*H.z^2) * (H.pause i)^(-H.β)

lemma pauseFactor_pos (H : Target) (i : ℕ) : 0 < pauseFactor H i :=
  mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos H.hz _)))
    (rpow_pos_of_pos (H.duration i).1 _)

lemma undo_charge (H : Target) (i : ℕ)
    (h : 3*H.level i * (x * H.z) ≤ 8 * y) : x ≤ pauseFactor H i * y := by
  have hp := (H.duration i).1
  rw [pauseFactor,rpow_neg hp.le,← div_eq_mul_inv,div_div,div_mul_eq_mul_div]
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos H.hz _))
    (rpow_pos_of_pos hp _))]
  rw [Target.level] at h
  linarith only [h]

variable {E : Set World}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (hr : grid i ≤ Selection.distance s (y-x))
    (he : ∀ᵐ w ∂base a, w ∈ E → w ∈ simultaneous H j a d x y s u v)
include ha hd hu hv hs hc hj hr he

theorem joint_chain :
    (base a).real E ≤ pauseFactor H i * (∫ w, shortValue H a d x y i u v w ∂base a) ∧
    pauseFactor H i * (∫ w, shortValue H a d x y i u v w ∂base a) ≤
      pauseFactor H i * (exp 1 * (net u * net v)) := by
  have hc' := short_charge ha hd hu hv hs hc hj hr MeasurableSet.univ he
  rw [univ_inter,setIntegral_univ] at hc'
  exact ⟨undo_charge H i hc',mul_le_mul_of_nonneg_left
    (short_budget ha hd hu hv H (close_means_apart hr hs hc)).le (pauseFactor_pos H i).le⟩

theorem conditional_chain (hm : MeasurableSet E) :
    ∀ᵐ w ∂base a,
      (base a)[E.indicator (fun _ => (1:ℝ)) | flow a 0] w ≤
        pauseFactor H i * (base a)[shortValue H a d x y i u v | flow a 0] w ∧
      pauseFactor H i * (base a)[shortValue H a d x y i u v | flow a 0] w ≤
        pauseFactor H i * (exp 1 * (net u * net v)) := by
  have hh := close_means_apart hr hs hc
  have hi := (short_budget ha hd hu hv H hh).int
  refine Eventually.and ?_ ((short_conditional ha hd hu hv H hh).mono fun _ hw =>
    mul_le_mul_of_nonneg_left hw (pauseFactor_pos H i).le)
  refine past_le (ℱ := flow a) (s := 0) stronglyMeasurable_condExp.measurable
    (measurable_const.mul stronglyMeasurable_condExp.measurable) integrable_condExp
    (integrable_condExp.const_mul (pauseFactor H i)) ?_
  intro F hF
  rw [setIntegral_condExp ((flow a).le _) ((integrable_const _).indicator hm) hF,
    setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,integral_const_mul,
    setIntegral_condExp ((flow a).le _) hi hF]
  exact undo_charge H i (short_charge ha hd hu hv hs hc hj hr hF he)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.undo_charge
#print axioms StableHeat.Cut.Concentration.joint_chain
#print axioms StableHeat.Cut.Concentration.conditional_chain

