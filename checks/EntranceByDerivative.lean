import checks.EntranceDamping

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

theorem entrance_by_derivative (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (μ : State) :
    ∃ C > 0, ∀ {ε T x h L : ℝ} {f : ℝ → ℝ},
      Spot N μ X w ε T x → h ∈ Icc ε 1 → L ∈ Ioc (0:ℝ) 1 → Gaussian b L f →
      (∫ ω, 1 - Observable a X T x h f ω ∂biased P a ε w T x) ≤ C*L^(a-1) := by
  obtain ⟨C,hC,hc⟩ := small_test_pair ha hb μ
  refine ⟨2*C,by positivity,?_⟩
  intro ε T x h L f H hh hL hf
  have hp := H.he.1.trans_le hh.1
  have J : Local a (max 1 (1/b)) L h (test a h f) :=
    local_test hb (le_max_left _ _) (le_max_right _ _) hf.1 hL.1.le hf.2 hp
  obtain ⟨hy,hv⟩ := hc H.he.1 hh.1 hh.2 H.ht.1 hL.1.le hf x
  have hq := lower_amount_ratio ha H.he.1 hp (hh.2.trans H.ht.1) hL hC hy hv H.terminal_pos
  have hu := H.prob
  have hl := hL.1
  have hw := hf.1
  rw [Observable,integral_sub (integrable_const _) (H.variable_int J.hg),
    integral_const,probReal_univ,one_smul,H.Z_expect,H.ratio J.hg (by unfold test; fun_prop)]
  exact (sub_le_sub_left hq 1).trans (small_exp (by positivity)).2

end StableHeat.Mix

#print axioms StableHeat.Mix.entrance_by_derivative

