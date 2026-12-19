import checks.UniformThroughWindows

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


variable {J n : ℕ}
local notation "p₀" => StableHeat.p
lemma growth_from_windows (ha : a ∈ Ioo (1:ℝ) 2) (hβ : 0 < β)
    (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B) (hz : 0 < z)
    (hg : WindowGain a β k L (C+2*L*B) c z) : GrowthBound a β k L C c B z := by
  intro j K hK
  obtain ⟨E,hE,hf⟩ := compact_place hK B
  filter_upwards [self_mem_nhdsWithin,uniform_path ha hL hc hz hβ hg j hE B]
    with d hd h ν hν x hx w hw m hm hl
  have hpos := (mul_pos hc (rpow_pos_of_pos (grid_pos j) (StableHeat.p a))).trans_le hm.1
  have hp := one_lt_p ha
  have hw' := hw.2.trans (mul_le_of_le_one_right hB
    (rpow_le_one (grid_pos _).le (grid_le _) (zero_le_one.trans hp.le)))
  have hh := h (place ν x w) (hf ν hν x hx w ⟨hw.1,hw'⟩) x hx m hm (fun i hi =>
    by
      obtain ⟨h₁,h₂⟩ := atom_charge hp hL hB hw hi ν x
      linarith only [hl i hi,h₁,h₂])
  let H := couple_place ha (show 0 < d from hd) (place ν x w) x hpos
  let _ := H.prob
  dsimp only
  rw [← place_twice ν x hw.1 hpos.le]
  exact ⟨H.prob,hh⟩

theorem growth_by_stopping (ha : a ∈ Ioo (1:ℝ) 2) (hp : StableHeat.p a < 10/9) (hβ : StableHeat.p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∀ B ≥ 0,
      ∃ z > 0, GrowthBound a β k L C c B z := by
  filter_upwards [Growth.multi_by_stopping.{0} ha hp hβ] with k hk
  filter_upwards [self_mem_nhdsWithin,hk] with L hL hl
  intro C hC c hc B hB
  have hL' : 0 < L := hL
  obtain ⟨z,hz,hg⟩ := hl (C+2*L*B) (by positivity) c hc
  exact ⟨z,hz,growth_from_windows ha ((zero_lt_one.trans (one_lt_p ha)).trans hβ)
    hc hL'.le hB hz hg⟩

end StableHeat.Cut

#print axioms StableHeat.Cut.growth_from_windows
#print axioms StableHeat.Cut.growth_by_stopping

