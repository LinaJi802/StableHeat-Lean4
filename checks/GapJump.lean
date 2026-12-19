import checks.SingleAtom

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



open SPDE.Dynkin Function

def gapRoot (a d : ℝ) (μ ν : State) (t : ℝ) (ω : World) (y : ℝ) :=
  root a (density a d μ t ω y) - root a (density a d ν t ω y)

lemma gapSize_eq (ha : 0 < a) (hd : 0 ≤ d) (μ ν ω) (p : Mark) :
    gapSize a d μ ν ω p =
      J a d (density a d μ p.1 ω p.2.1) p.2.2 - J a d (density a d ν p.1 ω p.2.1) p.2.2 := by
  rw [gapSize,size_J ha hd,size_J ha hd]

namespace Couple
variable (H : Couple a d μ ν m)
include H

lemma jump_bound (h : Good a d μ ω) (hp : 0 ≤ p.2.2) :
    0 ≤ gapSize a d μ ν ω p ∧ gapSize a d μ ν ω p ≤ p.2.2 * gapRoot a d μ ν p.1 ω p.2.1 := by
  have ha := zero_lt_one.trans H.ha.1
  refine ⟨sub_nonneg.mpr (h.ordered_size ha H.hd.le H.order p),?_⟩
  have hr := Jump.root_mono ha (density_nn a d ν p.1 ω p.2.1)
    (h.ordered_density ha H.hd.le H.order _ _)
  rw [gapSize_eq ha H.hd.le,gapRoot,mul_comm,sub_mul,sub_le_iff_le_add,J,J]
  refine max_le ?_ (add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hr hp))
    (le_max_right ..))
  exact le_trans (by ring_nf; exact le_refl _)
    (add_le_add_right (le_max_left (root a (density a d ν p.1 ω p.2.1) * p.2.2 - d) 0) _)

lemma mass_jump (h : Good a d μ ω) (v : Good a d ν ω) (hp : N ω {p} ≠ 0) :
    excess a d μ ν p.1 ω - leftLim (fun r => excess a d μ ν r ω) p.1 = gapSize a d μ ν ω p := by
  have ha := zero_lt_one.trans H.ha.1
  have ht := (h.atPoint hp).1.1
  have hl := (h.mass_left ha H.hd.le ht).sub (v.mass_left ha H.hd.le ht)
  rw [excess,capital,show leftLim (fun r => excess a d μ ν r ω) p.1 = _ from
    leftLim_eq_of_tendsto hl,sub_sub_sub_comm,h.single_atom ha H.hd.le hp,v.single_atom ha H.hd.le hp]
  rfl

end Couple

end StableHeat.Cut

#print axioms StableHeat.Cut.gapSize_eq
#print axioms StableHeat.Cut.Couple.jump_bound
#print axioms StableHeat.Cut.Couple.mass_jump

