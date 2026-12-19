import checks.RankDeviationProbability
import checks.RankedTrials

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma separate_integrable {D : Mix.Bounds} (hs : Trials a μ B K C H D) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : 0 < K) (hc : 0 < C) :
    ∃ ξ > 0, ∀ Z : World → ℝ, Measurable Z → Integrable Z (base a) → ∀ᶠ d in 𝓝[>] (0:ℝ), ξ < (base a).real ({w | ξ < |Area.cutoff a μ d w - Z w|}) := by
  let R := (lowRate H*C)^2/(4*secondBound a B K H D)
  have hr : 0 < R := div_pos (pow_pos (mul_pos (lowRate_pos H) hc) 2)
    (mul_pos (by norm_num) (secondBound_pos _ _ hk ..))
  let ξ := min (displacement H/8) (R/2)
  have hz := displacement_pos H
  have hξ : 0 < ξ := lt_min (by positivity) (_root_.half_pos hr)
  refine ⟨ξ,hξ,fun Z hm hi => ?_⟩
  obtain ⟨n,hn⟩ := (coarse_approx hm hi
    (show 0 < displacement H/4 by positivity) (_root_.half_pos hr)).exists
  let F := coarse a Z n
  let E := {w | displacement H/4 ≤ |F w - Z w|}
  have hE : (base a).real E < R/2 := hn
  have ht := (radius_lim (zero_lt_one.trans ha.1)).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (grid_pos n)))).exists
  obtain ⟨U,hU,hD,hd⟩ := hs j hj
  filter_upwards [hd] with d h
  have hl := deviation_probability h.1 (by rwa [hU]) (r := grid n) (by rw [hU];exact hj'.le)
    (coarse_known a Z n) (coarse_meas ..) hc h.2
  rw [hD] at hl
  have hsub : deviation a μ d H F ⊆ {w | ξ < |Area.cutoff a μ d w - Z w|} ∪ E := by
    intro w hw
    change displacement H/2 ≤ |Area.cutoff a μ d w - F w| at hw
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hl' := not_le.mp (show ¬ displacement H/4 ≤ |F w - Z w| from he)
    have hh := abs_sub_le (Area.cutoff a μ d w) (Z w) (F w)
    rw [abs_sub_comm (Z w) (F w)] at hh
    change ξ < |Area.cutoff a μ d w - Z w|
    have hle : ξ ≤ displacement H/8 := min_le_left ..
    linarith only [hle,hw,hz,hl',hh]
  have he : R ≤ (base a).real ({w | ξ < |Area.cutoff a μ d w - Z w|}) + (base a).real E :=
    hl.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  exact lt_of_le_of_lt (min_le_right ..) (by linarith only [hE,he])

theorem uniform_avoidance (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, ∀ Z : World → ℝ, Measurable Z → Integrable Z (base a) →
      ∀ᶠ d in 𝓝[>] (0:ℝ), ξ < (base a).real {w | ξ < |Area.cutoff a μ d w - Z w|} := by
  obtain ⟨B,_,K,hK,C,hC,H,D,hs⟩ := ranked_trials ha hl hμ
  exact separate_integrable hs ha hK hC

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.separate_integrable
#print axioms StableHeat.Cut.Ranked.uniform_avoidance

