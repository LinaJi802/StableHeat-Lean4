import checks.UniformPrice

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}



lemma after_proposal (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hp : eligible a U.j p)
    (hv : 0 ≤ v) (hc : U.check a p.2.1 ν v) :
    mass (Cut.place ν p.2.1 (Cut.J a d v p.2.2)) ≤ U.H.c₃ + major a U.H := by
  have ha' := zero_lt_one.trans ha.1
  have he := jump_cap ha hd.le hv hc.1.1 (show p.2.2 < 2*radius a U.j from
    ((fullBand_eq ha' U.j) ▸ hp.2 : p.2.2 ∈ Ico (radius a U.j) (2*radius a U.j)).2).le
  rw [Cut.place_mass _ _ (Cut.J_nn ..)]
  exact add_le_add hc.1.2.1 (he.trans (mul_le_of_le_one_right (major_pos ..).le (weight_le ha U.j)))

def restartBound (a : ℝ) (H : Bounds) := (relax H).c₃ + major a (relax H)

lemma uniform_affordable (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : localFees a B (restartBound a H) C) (j : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ U : Rule, U.H = H → U.j = j → Affordable a d B C (widened U) := by
  filter_upwards [self_mem_nhdsWithin,hf j] with d hd hh U hU hj ν _ p hp v hv hc
  have he := after_proposal ha hd hp hv hc
  have hm : mass (Cut.place ν p.2.1 (Cut.J a d v p.2.2)) ≤ restartBound a H := by
    rw [← hU]
    exact he
  apply tax_bound ha (box_time hp.1).1
  rw [show (widened U).j = j from hj]
  exact hh _ hm _ (box_space hp.1)

lemma uniform_constants (ha : a ∈ Ioo (1:ℝ) 2) (hB : 1 < B)
    (hb : B < 3-2*ρ₀) (H : Bounds) :
    ∃ C > 0, localFees a B (restartBound a H) C := by
  have hh := admissible_slack ha hb
  obtain ⟨C,hC,h⟩ := uniform_price ha hB hb
    (show 0 ≤ restartBound a H from (add_pos (relax H).p₃ (major_pos ..)).le)
  have hi := price_positive hB hh.2.2.1 hh.2.2.2
  exact ⟨_,mul_pos hC (two_pos.trans_le hi),h⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.after_proposal
#print axioms StableHeat.Selection.Randomized.uniform_affordable
#print axioms StableHeat.Selection.Randomized.uniform_constants

