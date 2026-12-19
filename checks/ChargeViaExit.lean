import checks.BothTimeCases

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

theorem TwoPaths.charge_by_exit (h : TwoPaths a d μ U.j ω p q)
    (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hb : together U a d μ B K c p q ω)
    (hr : 0 < r) (hdist : grid i ≤ sep p q) (hr' : r ≤ 2*grid i) :
    (∫⁻ w, demand H a d U.j p q i (observed a d μ U.j p q ω) w ∂base a) ≤
      fee H a U r * ENNReal.ofReal (net (stopped a d μ U.j p q ω)) := by
  have hv := h.later_bound hs hc hb.2
  have he := charge_requisite hs.ha hs.hd.1 h.ordered hv.1 hs.hj
    (sub_nonneg.mpr h.ht.le) (x := p.2.1) (y := q.2.1) hdist H
  have hf := H.shell_bound hr hr' measureReal_nonneg he
  have hp := mul_pos H.factor_pos (rpow_pos_of_pos hr (-H.power))
  have hn := mul_pos (Selection.weight_pos a U.j) (rpow_pos_of_pos hr (-H.power))
  have hm : MeasurableSet (requisite H a d p.2.1 q.2.1 (q.1-p.1) U.j i
      (stopped a d μ U.j p q ω) (laterSeed a d μ U.j ω p q)) :=
    requisite_read _ _ _ _ _ _ _ _ measurable_const measurable_const measurable_id'
  unfold demand
  rw [flag_integral _ (I := fun w => w ∈ requisite H a d p.2.1 q.2.1 (q.1-p.1) U.j i
      (observed a d μ U.j p q ω).1 (observed a d μ U.j p q ω).2) hm,ofPred_mem_eq,fee,
      ← ENNReal.ofReal_mul (pairRate_pos ..).le,
      ← ENNReal.ofReal_mul (mul_pos (pairRate_pos ..) hn).le,
      ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (mul_nonneg (mul_pos (pairRate_pos ..) hn).le h.ordered.nn)]
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv.2 h.ordered.nn) hp.le).trans_eq ?_)
  unfold pairRate
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.TwoPaths.charge_by_exit

