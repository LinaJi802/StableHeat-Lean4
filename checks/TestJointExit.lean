import checks.ChargeViaExit

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g₁ : Λ → Coins} {P Q : Λ → Mark}

variable (hs : Setup a d μ B K H U) (hq : eligible a U.j q)
  (ht : p.1 < q.1) (h : ∀ᵐ ω ∂base a, TwoPaths a d μ U.j ω p q)
  (hA : MeasurableSet[flow a q.1] A)
include hs hq ht h hA

theorem tested_by_exit (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hdist : grid i ≤ sep p q) (hr' : r ≤ 2*grid i) :
    twice a p q A (bothHit U a d μ B K H c) ≤ fee H a U r * atCut U a d μ B K c p q A := by
  have hm : MeasurableSet[flow a q.1] {ω | ω ∈ A ∧ together U a d μ B K c p q ω} :=
    hA.inter (past_both _ _ _ _ _ _ _ ht.le)
  have he := future_weighted (positive_time hq).le hm (observed_past a d μ U.j p q)
    (demand_meas H a d U.j p q i)
  refine le_trans (lintegral_mono_ae ?_) (he.trans_le ?_)
  · filter_upwards [h] with ω hw
    by_cases hb : ω ∈ A ∧ (p.1 < q.1 ∧ hit U a d μ B K H c (mark a (mark a ω p) q) p ∧
        hit U a d μ B K H c (mark a (mark a ω p) q) q)
    · obtain ⟨ha,_,hp,hq'⟩ := hb
      have hb' : ω ∈ A ∧ together U a d μ B K c p q ω := ⟨ha,hp.1,hq'.1⟩
      rw [bothHit,yes ha,yes ⟨ht,hp,hq'⟩,yes hb',one_mul,one_mul]
      exact (yes (hw.needs hs.hj i hp hq')).symm.le
    rw [bothHit,← flag_and,no hb]
    exact zero_le
  rw [atCut,← lintegral_const_mul' _ _ (fee_finite H a U r)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω hw
  by_cases hb : ω ∈ A ∧ together U a d μ B K c p q ω
  · rw [yes hb,one_mul,one_mul]
    exact hw.charge_by_exit hs hc hb.2 hr hdist hr'
  rw [no hb,zero_mul,zero_mul,mul_zero]

theorem at_second_by_exit (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) (hr : grid i ≤ sep p q) :
    twice a p q A (bothHit U a d μ B K H c) ≤
      fee H a U (grid i) * atCut U a d μ B K c p q A :=
  tested_by_exit hs hq ht h hA hc (grid_pos _) hr
    (by linarith only [grid_pos i])

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.tested_by_exit
#print axioms StableHeat.Cut.Concentration.at_second_by_exit

