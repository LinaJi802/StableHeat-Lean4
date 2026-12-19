import StableHeat.Tail.Ordered

/-! The predictable excess jumps have action bounded by the initial advantage times the stable power. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base toll
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

open Poisson SPDE.Dynkin Function
variable {B D z₀ : ℝ}


abbrev income (a d : ℝ) (μ : State) (t c : ℝ) := reward a d μ 0 t (fun _ _ => c)
def wage (a d : ℝ) (μ ν : State) (t c : ℝ) (ω : World) (p : Mark) :=
  |income a d μ t c ω p - income a d ν t c ω p|

lemma income_aware (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) (c) :
    Aware a (income a d μ t c) :=
  reward_aware ha hd μ le_rfl ht measurable_const (fun _ _ => le_refl |c|)

lemma Good.ordered_size (hw : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (ho : (ν : Measure ℝ) ≤ μ) (p) : size a d ν ω p ≤ size a d μ ω p := by
  rw [size_J ha hd,size_J ha hd]
  have hn := density_nn a d ν p.1 ω p.2.1
  rcases le_total 0 p.2.2 with h|h
  · exact J_mono ha d hn (hw.ordered_density ha hd ho _ _) h
  refine max_le ?_ (J_nn ..)
  exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (root_nonneg _ hn) h).trans hd)).trans (J_nn ..)

namespace Couple
variable (H : Couple a d μ ν m)
include H
lemma wage_bound (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Budget (coins a) (fun q => toll (wage a d μ ν t c q.1 q.2)) (t*(c^a*m)) := by
  let F := fun ω p => toll (wage a d μ ν t c ω p)
  let g := fun r x ω => c^a * |density a d μ r ω x - density a d ν r ω x|
  have hi : Aware a (wage a d μ ν t c) :=
    ((income_aware H.ha H.hd μ ht c).sub (income_aware H.ha H.hd ν ht c)).absolute
  have h₁ : Budget (volume.restrict (Ioc (0:ℝ) t)) (fun _ => c^a*m) (t*(c^a*m)) := by
    simpa [Real.volume_real_Ioc,ht] using Budget.constant (volume.restrict (Ioc (0:ℝ) t))
      (mul_nonneg (rpow_nonneg hc a) H.pos.le)
  refine schedule (H := F) (toll_cont.measurable.comp hi.meas) (fun _ _ => toll_nn _) le_rfl
    (fun ω p hp => by simp only [F,wage,income,reward,ite_eq_right hp,toll,sub_self,abs_zero,κ_zero]) h₁
    (F := fun r x => ∫ ω, g r x ω ∂base a) (G := g) ?_ ?_ ?_
  · exact fun _ hr => ((H.density_gap hr.1).scale (rpow_nonneg hc a)).project
  · intro r hr x
    exact ⟨ae_of_all _ fun _ => mul_nonneg (rpow_nonneg hc a) (abs_nonneg _),
      (((density_budget H.ha H.hd μ hr.1 x).int.sub
        (density_budget H.ha H.hd ν hr.1 x).int).abs.const_mul _),le_rfl⟩
  intro r hr x ω
  simp only [F,wage,income,reward,ite_eq_left hr,size_J (zero_lt_one.trans H.ha.1) H.hd.le]
  exact toll_cut H.ha H.hd (density_nn ..) (density_nn ..) hc

lemma wage_increment (ht : 0 ≤ t) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂base a, centered a (wage a d μ ν t c) ω = c*excess a d μ ν t ω - c*m := by
  filter_upwards [good H.ha H.hd μ,(income_aware H.ha H.hd μ ht c).centered_sub
      (income_aware H.ha H.hd ν ht c),mass_increment H.ha H.hd μ ht c,
    mass_increment H.ha H.hd ν ht c] with ω h h' hm hn
  have he : wage a d μ ν t c ω = fun p => income a d μ t c ω p - income a d ν t c ω p := by
    ext p
    apply abs_of_nonneg
    unfold income reward
    split
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h.ordered_size
        (zero_lt_one.trans H.ha.1) H.hd.le H.order _) hc)
    simp
  rw [centered,sumN,Cloud.price,he]
  change centered a (fun w p => income a d μ t c w p - income a d ν t c w p) ω = _
  rw [h',income,income,hm,hn,excess,capital,← H.init]
  ring

end Couple
end StableHeat.Cut

