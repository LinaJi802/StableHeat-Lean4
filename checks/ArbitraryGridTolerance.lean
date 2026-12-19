import checks.GridMaxima

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}
variable {J : ℕ} {η : ℝ}

theorem Weak.prefix_by_maxima {η ξ : ℝ} {F : ℕ → Ω → ℝ} (H : Weak P F J C r)
    (hη : 0 < η) (hξ : 0 < ξ) (he : ∀ j < J, (∫ ω, 1-F j ω ∂P) ≤ η/2) :
    1-ξ ≤ P.real {ω | ∀ n ≤ J,
      ∑ j ∈ Finset.range n, (1-F j ω) ≤ η*n+prefixAllowance (deviation C r) (η/2) ξ} := by
  have hu : 1 ≤ deviation C r ^ 2 := by
    have hc := H.const
    have hr := sub_pos.mpr H.range.2
    rw [deviation,sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have h := variance_prefix (P := P) (J := J) (centered P F) (sqrt_nonneg _ : 0 ≤ deviation C r)
    (half_pos hη) hξ (fun j _ => ⟨(H.square j).1,(H.square j).2.trans hu⟩) H.variance
  apply h.trans
  refine measureReal_mono ?_
  intro ω hω n hn
  have hb : partialSum (centered P F) n ω ≤ η/2*n + prefixAllowance (deviation C r) (η/2) ξ := by
    rcases n.eq_zero_or_pos with e|e
    · subst n
      simp only [partialSum,Finset.range_zero,Finset.sum_empty,prefixAllowance]
      positivity
    · have hh := (le_abs_self _).trans (hω n hn 0 e)
      simpa [partialSum,deviation] using hh
  have hc (j) (hj : j ∈ Finset.range n) : 1 - F j ω ≤ centered P F j ω + η/2 := by
    have hh := he j ((Finset.mem_range.mp hj).trans_le hn)
    rw [integral_sub (integrable_const _) (H.int j),integral_const,probReal_univ,one_smul] at hh
    unfold centered; linarith
  apply (Finset.sum_le_sum hc).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold partialSum at hb
  linarith

end StableHeat.Mix

#print axioms StableHeat.Mix.Weak.prefix_by_maxima

