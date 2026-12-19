import checks.MassMartingales
import checks.ExcessProbability

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



lemma raw_place_gap (ν : State) (x m : ℝ) :
    (place ν x m : Measure ℝ) - (ν : Measure ℝ) = ENNReal.ofReal m • Measure.dirac x := by
  ext A hA
  rw [Measure.sub_apply hA (place_le ν x m),place_raw,add_apply,
    ENNReal.add_sub_cancel_left (measure_ne_top _ _)]

theorem Couple.starts_at_atom (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ν : State)
    (x : ℝ) (hm : 0 < m) :
    ∀ᵐ ω ∂base a, excess a d (place ν x m) ν 0 ω = m ∧
      (state a d (place ν x m) 0 ω : Measure ℝ) - (state a d ν 0 ω : Measure ℝ) =
        ENNReal.ofReal m • Measure.dirac x ∧
      excessLaw (state a d (place ν x m) 0 ω) (state a d ν 0 ω) = Measure.dirac x := by
  have hi := (couple_place ha hd ν x hm).init
  have ha' := zero_lt_one.trans ha.1
  filter_upwards [good ha hd (place ν x m),good ha hd ν] with ω h v
  rw [excess,capital,h.initial ha' hd.le,v.initial ha' hd.le,excessLaw,hi,raw_place_gap,
    smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,
    one_smul]
  exact ⟨rfl,rfl,rfl⟩

end StableHeat.Cut

#print axioms StableHeat.Cut.raw_place_gap
#print axioms StableHeat.Cut.Couple.starts_at_atom

