import checks.GapJump

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



open Function

lemma Good.no_change_without_atom (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (ht : ∀ p : Mark, p.1 = t → N ω {p} = 0) :
    mass (state a d μ t ω) = mass (state a d μ t (wipe t ω)) := by
  rw [← sub_eq_zero,h.mass_changes ha hd]
  refine Finset.sum_eq_zero fun p hp => ite_eq_left
    (lt_of_le_of_ne (h.supported hp).2 fun e => h.has_atom hp (ht p e))

theorem Couple.no_negative_jump (H : Couple a d μ ν m) :
    ∀ᵐ ω ∂base a, (∀ t : ℝ, 0 < t →
        leftLim (fun s => excess a d μ ν s ω) t ≤ excess a d μ ν t ω) ∧
      (∀ p : Mark, N ω {p} ≠ 0 →
        excess a d μ ν p.1 ω - leftLim (fun s => excess a d μ ν s ω) p.1 = gapSize a d μ ν ω p ∧
        gapSize a d μ ν ω p ∈ Icc 0 (p.2.2 * gapRoot a d μ ν p.1 ω p.2.1)) := by
  filter_upwards [good H.ha H.hd μ,good H.ha H.hd ν] with ω h v
  refine ⟨?_,fun p hp => ⟨H.mass_jump h v hp,H.jump_bound h (h.atPoint hp).1.2.le⟩⟩
  intro t ht
  by_cases he : ∃ p : Mark, p.1 = t ∧ N ω {p} ≠ 0
  · obtain ⟨p,rfl,hp⟩ := he
    exact sub_nonneg.mp ((H.mass_jump h v hp).symm ▸ (H.jump_bound h (h.atPoint hp).1.2.le).1)
  push Not at he
  have ha := zero_lt_one.trans H.ha.1
  have hl := (h.mass_left ha H.hd.le ht).sub (v.mass_left ha H.hd.le ht)
  rw [show leftLim (fun s => excess a d μ ν s ω) t = _ from leftLim_eq_of_tendsto hl,
    excess,capital,h.no_change_without_atom ha H.hd.le he,v.no_change_without_atom ha H.hd.le he]

end StableHeat.Cut

#print axioms StableHeat.Cut.Good.no_change_without_atom
#print axioms StableHeat.Cut.Couple.no_negative_jump

