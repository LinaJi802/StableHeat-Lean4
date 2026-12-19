import StableHeat.Pack.Series

/-! Lemma 3.5. Uniform positive expected mass and the pathwise packing bound. The rule uses the two subintervals exchanged by the half-period quantile shift, and charges all earlier proposals. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


structure Selected (a d : ℝ) (μ : State) (B K : ℝ) (U : Rule) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hl : Lambda a < 1
  hB : 1 < B
  hK : 0 < K
  hd : d ∈ Ioc 0 (small a U.H * weight a U.j)

namespace Selected
variable (h : Selected a d μ B K U)
include h
lemma lists : ∀ᵐ ω ∂base a, ∃ S, Roster a d μ B K U ω S := rosters h.ha h.hl _ _ _ _ _

lemma ball (hs : Roster a d μ B K U ω S) (hp : p ∈ S) (hr : 0 < r) :
    (near S p r).card * weight a U.j ≤ K*(2*r)^B :=
  hs.packed.ball (weight_pos ..).le (zero_le_one.trans h.hB.le) h.hK.le hp hr

lemma upper : U.supply a d μ B K ≤ ENNReal.ofReal (major a U.H*(K+1)) := by
  refine le_trans ?_ (show (∫⁻ _ in univ, ENNReal.ofReal (major a U.H*(K+1)) ∂base a) ≤ _
    by simp)
  rw [Measure.restrict_univ]
  apply lintegral_mono_ae
  filter_upwards [h.lists] with ω hw
  obtain ⟨S,hS⟩ := hw
  have hn := hS.packed.total ⟨(weight_pos ..).le,weight_le h.ha _⟩
    (zero_le_one.trans h.hB.le) h.hK.le
  have he : ∀ p, flag (U.take a d μ B K ω p)*ENNReal.ofReal (U.massAt a d μ ω p) ≠ 0 →
      U.take a d μ B K ω p := by
    intro p hp; by_contra hf; exact hp (by rw [no hf,zero_mul])
  rw [hS.total he]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (major a U.H * weight a U.j))
    (fun p hp => ?_)) ?_
  · rw [yes (hS.take hp),one_mul]
    exact ENNReal.ofReal_le_ofReal (U.massAt_bounds h.ha h.hl h.hd (hS.take hp).1).2
  · rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn (major_pos ..).le)

end Selected

def Packing (a : ℝ) (μ : State) (B η L K c : ℝ) (H : Bounds) : Prop :=
  ∀ j, ∃ U : Rule, U.H = H ∧ U.η = η ∧ U.L = L ∧ U.j = j ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), Selected a d μ B K U ∧ ENNReal.ofReal c ≤ U.supply a d μ B K ∧
      ∀ ω S, Roster a d μ B K U ω S → ∀ p ∈ S, ∀ R > 0,
        (near S p R).card * weight a j ≤ K*(2*R)^B

theorem packing (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0)
    (hB : 1 < B) (hb : B < 3-2*ρ₀) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ K > 0, ∃ c > 0, ∃ H : Bounds, Packing a μ B η L K c H := by
  filter_upwards [self_mem_nhdsWithin,Mix.screen ha hμ (Joint.canonicalRun ha μ).solution hη]
    with L hL hs
  obtain ⟨c,hc,H,hs⟩ := hs
  let D := relax H
  obtain ⟨C,hC,hf⟩ := fees ha hB hb (add_pos D.p₃ (major_pos a D)).le
  let K := thresholdCost a C D
  have hK := thresholdCost_pos ha hC D
  have hg := minor_pos (zero_lt_one.trans ha.1) D
  refine ⟨K,hK,minor a D*(c/32*rate a/2),mul_pos hg (div_pos
    (mul_pos (by positivity) (rate_pos ha)) two_pos),D,fun j => ?_⟩
  obtain ⟨U,hU,hL',hη',hj,h⟩ := score_mean ha (show 0 < L from hL).le hc hs j
  change U.H = D at hU
  have hu : Fees a B (U.H.c₃+major a U.H) C := by rw [hU]; exact hf
  have hv : K = thresholdCost a C U.H := by rw [hU]
  refine ⟨U,hU,hη',hL',hj,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mul_pos (small_pos a U.H) (weight_pos a U.j))),h,affordable ha hl U hu]
    with d hd hd' h₁ h₂
  have hw : Selected a d μ B K U := ⟨ha,hl,hB,hK,hd,(show d < _ from hd').le⟩
  refine ⟨hw,?_,fun ω S hr p hp R hR => by rw [← hj]; exact hw.ball hr hp hR⟩
  rw [ENNReal.ofReal_mul hg.le,← hU]
  rw [← hj] at h₁
  exact (mul_le_mul_right (U.many_weight ha hl hw.hd.1 hC h₂ hv
    (show 0 < c/32 by positivity) h₁) _).trans (U.supply_lower ha hl hw.hd μ B K)

end StableHeat.Selection

