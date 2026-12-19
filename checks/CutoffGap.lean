import checks.NoiseApproximation
import StableHeat.Area.Separation

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

/-- Comparing against the restricted-noise conditional expectation of
any fixed cutoff b gives a direct gap. No hypothetical limit is required. -/
lemma Trials.away {D : Mix.Bounds} (hs : Trials a μ B K C H D) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : 0 < K) (hc : 0 < C) :
    ∃ ξ > 0, ∀ b > 0, ∀ᶠ d in 𝓝[>] (0:ℝ), ξ < (base a).real (Area.apart a μ d b ξ) := by
  let R := (lowRate H*C)^2/(4*secondRate a B K H D)
  have hr : 0 < R := div_pos (pow_pos (mul_pos (lowRate_pos H) hc) 2)
    (mul_pos (by norm_num) (secondRate_pos _ _ hk ..))
  let ξ := min (displacement H/8) (R/2)
  have hz := displacement_pos H
  have hξ : 0 < ξ := lt_min (by positivity) (_root_.half_pos hr)
  refine ⟨ξ,hξ,fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := (coarse_approx (Area.mcutoff ..) (cutoff_int ha hb μ)
    (show 0 < displacement H/4 by positivity) (_root_.half_pos hr)).exists
  let F := coarse a (Area.cutoff a μ b) n
  let E := {w | displacement H/4 ≤ |F w - Area.cutoff a μ b w|}
  have hE : (base a).real E < R/2 := hn
  have ht := (radius_lim (zero_lt_one.trans ha.1)).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (grid_pos n)))).exists
  obtain ⟨U,hU,hD,hd⟩ := hs j hj
  filter_upwards [hd] with d h
  have hl := far_from_known h.1 (by rwa [hU]) (r := grid n) (by rw [hU];exact hj'.le)
    (coarse_known a (Area.cutoff a μ b) n) (coarse_meas ..) hc h.2
  rw [hD] at hl
  have hsub : deviation a μ d H F ⊆ Area.apart a μ d b ξ ∪ E := by
    intro w hw
    change displacement H/2 ≤ |Area.cutoff a μ d w - F w| at hw
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hl' := not_le.mp (show ¬ displacement H/4 ≤ |F w - Area.cutoff a μ b w| from he)
    have hh := abs_sub_le (Area.cutoff a μ d w) (Area.cutoff a μ b w) (F w)
    rw [abs_sub_comm (Area.cutoff a μ b w) (F w)] at hh
    change ξ < |Area.cutoff a μ d w - Area.cutoff a μ b w|
    have hle : ξ ≤ displacement H/8 := min_le_left .. 
    linarith only [hle,hw,hz,hl',hh]
  have he : R ≤ (base a).real (Area.apart a μ d b ξ) + (base a).real E :=
    hl.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  exact lt_of_le_of_lt (min_le_right ..) (by linarith only [hE,he])

theorem cutoff_gap (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ ξ > 0, Area.Gap a μ ξ := by
  obtain ⟨B,_,K,hK,C,hC,H,D,hs⟩ := trials ha hl hμ
  obtain ⟨ξ,hξ,h⟩ := hs.away ha hK hC
  have hv n : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) (grid n) := Ioo_mem_nhdsGT (grid_pos n)
  choose d hd he using fun n => ((hv n).and (h _ (grid_pos n))).exists
  refine ⟨ξ,hξ,d,grid,fun n => (hd n).1,grid_pos,?_,Mix.grid_lim,he⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Mix.grid_lim
    (fun n => (hd n).1.le) (fun n => (hd n).2.le)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.Trials.away
#print axioms StableHeat.Cut.Concentration.cutoff_gap

