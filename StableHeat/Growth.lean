import StableHeat.Transfer.Atom

/-! Proposition 4.3. The constants are uniform over all histories satisfying the indicated restrictions. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}

/-- `w` is the lower jump, `m` the advantage of the upper jump. -/
def GrowthBound (a β k L C c B z : ℝ) : Prop :=
  ∀ j : ℕ, ∀ K : Set State, IsCompact K → ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ ν ∈ K, ∀ x ∈ Icc (-B) B, ∀ w ∈ Icc 0 (B*grid j^StableHeat.p a),
    ∀ m ∈ Icc (c*grid j^StableHeat.p a) B, (∀ i ≤ j, Mix.ledger a L x i ν ≤ k*i+C) →
    let Y := place ν x w
    let X := place ν x (w+m)
    IsProbabilityMeasure (biased a d X Y m) ∧
    Likely (biased a d X Y m) (1/5) (LowerPath (excess a d X Y) j β z)

lemma compact_place {K : Set State} (hK : IsCompact K) (B : ℝ) :
    ∃ E : Set State, IsCompact E ∧
      ∀ ν ∈ K, ∀ x ∈ Icc (-B) B, ∀ w ∈ Icc 0 B, place ν x w ∈ E := by
  let f := fun y : State × ℝ × ℝ => place y.1 y.2.1 y.2.2
  have hf : Continuous f := cplace continuous_fst continuous_snd.fst continuous_snd.snd
  exact ⟨_,(hK.prod ((isCompact_Icc (a := -B) (b := B)).prod
    (isCompact_Icc (a := 0) (b := B)))).image hf,fun ν hν x hx w hw =>
    ⟨(ν,x,w),⟨hν,hx,hw⟩,rfl⟩⟩

lemma growth_from_grid (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hβ : b < β)
    (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B) (hz : 0 < z)
    (hg : GridGain.{0} a b k L (C+2*L*B) c z) : GrowthBound a β k L C c B (safe b β (z/2)) := by
  intro j K hK
  obtain ⟨E,hE,hf⟩ := compact_place hK B
  filter_upwards [self_mem_nhdsWithin,uniform_checkpoints ha hL hc hz hg j hE B]
    with d hd h ν hν x hx w hw m hm hl
  have hpos := (mul_pos hc (rpow_pos_of_pos (grid_pos j) (StableHeat.p a))).trans_le hm.1
  have hp := one_lt_p ha
  have hw' := hw.2.trans (mul_le_of_le_one_right hB
    (rpow_le_one (grid_pos _).le (grid_le _) (zero_le_one.trans hp.le)))
  have hh := h (place ν x w) (hf ν hν x hx w ⟨hw.1,hw'⟩) x hx m hm (fun i hi =>
    (ledger_place hp hL hw.1 hw.2 hi ν x).trans (by linarith only [hl i hi]))
  let H := couple_place ha (show 0 < d from hd) (place ν x w) x hpos
  let _ := H.prob
  have ht := H.backed.interpolate hb hβ (half_pos hz) hh
  dsimp only
  rw [← place_twice ν x hw.1 hpos.le]
  exact ⟨H.prob,ht.weaken (by norm_num)⟩

theorem growth (ha : a ∈ Ioo (1:ℝ) 2) (hp : StableHeat.p a < 10/9) (hβ : StableHeat.p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∀ B ≥ 0,
      ∃ z > 0, GrowthBound a β k L C c B z := by
  obtain ⟨b,hb,hb'⟩ := exists_between hβ
  filter_upwards [grid_gain.{0} ha hp hb] with k hk
  filter_upwards [self_mem_nhdsWithin,hk] with L hL hl
  intro C hC c hc B hB
  have hL' : 0 < L := hL
  obtain ⟨z,hz,hg⟩ := hl (C+2*L*B) (by positivity) c hc
  exact ⟨_,safe_pos hb' (half_pos hz),growth_from_grid ha
    ((zero_lt_one.trans (one_lt_p ha)).trans hb) hb' hc hL'.le hB hz hg⟩

end StableHeat.Cut
