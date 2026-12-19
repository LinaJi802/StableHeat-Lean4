import checks.PauseWithParameters
import checks.SecondHistory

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

lemma long_required (hs : 0 ≤ s) (hc : H.pause i ≤ s) (hj : 1 ≤ j) (hx : succeeds H j x X) :
    H.level i ≤ net (X (min s (horizon j))) := by
  have hp := H.duration i
  have hm := (horizon_mem j).1
  have he := hx.1 (min s (horizon j)) ⟨le_min hs hm,min_le_right ..⟩
  have hh : H.pause i ≤ min s (horizon j) :=
    le_min hc (by linarith only [hp.2,horizon_long hj])
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.1.le
    (hh.trans (le_add_of_nonneg_left (grid_pos j).le)) H.hβ.le) H.hz.le).trans he

theorem TwoPaths.needs (h : TwoPaths a d μ U.j ω p q)
    (hj : 1 ≤ U.j) (i : ℕ)
    (hp : hit U a d μ B K H c (mark a (mark a ω p) q) p)
    (hq : hit U a d μ B K H c (mark a (mark a ω p) q) q) :
    future a q.1 ω ∈ requisite H a d p.2.1 q.2.1 (q.1-p.1) U.j i
      (stopped a d μ U.j p q ω) (laterSeed a d μ U.j ω p q) := by
  have hx₀ := hp.2
  have hy₀ := hq.2
  rw [branches,h.early] at hx₀
  rw [branches,h.late] at hy₀
  have hx := (recorded_iff h.rp h.op).mp hx₀
  have hy := (recorded_iff h.rq h.oq).mp hy₀
  have hs := sub_nonneg.mpr h.ht.le
  unfold requisite
  split
  next hc =>
    have he := succeeds_final hy
    rw [h.runQ _ (horizon_mem _).1] at he
    exact ⟨long_required hs hc hj hx,he⟩
  next hc =>
    have hh : q.1-p.1 ≤ horizon U.j := by linarith only [hc,(H.duration i).2,horizon_long hj]
    exact two_curves_pause hs (lt_of_not_ge hc) hj h.op h.oq h.rp h.rq hx hy (h.runP hh) h.runQ

def demand (H : Target) (a d : ℝ) (j : ℕ) (p q : Mark) (i : ℕ) (V : TwoSeeds) (w : World) :=
  flag (w ∈ requisite H a d p.2.1 q.2.1 (q.1-p.1) j i V.1 V.2)

lemma demand_meas (H a d j p q i) : Measurable (uncurry (demand H a d j p q i)) :=
  mflag (requisite_read _ _ _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.long_required
#print axioms StableHeat.Cut.Concentration.TwoPaths.needs
#print axioms StableHeat.Cut.Concentration.demand_meas

