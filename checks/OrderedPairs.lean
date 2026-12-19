import checks.SecondHistory

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

def claim (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (c : Coins)
    (ω : World) (p q : Mark) :=
  (ENNReal.ofReal (pairRate H a (relax U.H)) *
    Selection.price H.power (Selection.weight a U.j) p q) *
    (flag (accepted U a d μ B K ω c p ∧ accepted U a d μ B K ω c q) *
      ENNReal.ofReal (earned a d μ U.j ω p))

lemma mclaim (U a d μ B K H c) : jointM (claim U a d μ B K H c) :=
  (measurable_const.mul (mprice _ _ measurable_fst.snd measurable_snd)).mul
    ((mflag ((maccepted _ _ _ _ _ _ measurable_fst.fst measurable_const measurable_fst.snd).inter
      (maccepted _ _ _ _ _ _ measurable_fst.fst measurable_const measurable_snd))).mul
      (mearned _ _ _ _ measurable_fst.fst measurable_fst.snd).ennreal_ofReal)

lemma mbothHit (a d μ B K H c) (hj : 1 ≤ U.j) : jointM (bothHit U a d μ B K H c) :=
  mflag ((measurableSet_lt measurable_fst.snd.fst measurable_snd.fst).inter
    ((mhit _ _ _ _ _ _ hj measurable_fst.fst measurable_const measurable_fst.snd).inter
      (mhit _ _ _ _ _ _ hj measurable_fst.fst measurable_const measurable_snd)))

lemma claim_zero (U a d μ B K H c ω p) : claim U a d μ B K H c ω p p = 0 := by
  rw [claim,price_zero _ _ le_rfl,mul_zero,zero_mul]

lemma bothHit_zero (U a d μ B K H c ω p) : bothHit U a d μ B K H c ω p p = 0 :=
  no (fun h => lt_irrefl _ h.1)

lemma shell (hp : eligible a j p) (hq : eligible a j q) (ht : p.1 < q.1) :
    ∃ i, grid i < sep p q ∧ sep p q ≤ 2*grid i := by
  have hu : sep p q ≤ 1 := by
    rw [sep_le zero_le_one]
    constructor
    · rw [abs_of_pos (sub_pos.mpr ht)]
      linarith only [show 1 ≤ p.1 from (box_time hp.1).1,show q.1 ≤ 2 from (box_time hq.1).2]
    exact (abs_sub ..).trans ((add_le_add (box_space hq.1) (box_space hp.1)).trans (by norm_num))
  obtain ⟨i,h₁,h₂⟩ := grid_shell (sep_pos ht) hu
  exact ⟨i+1,h₁,h₂.trans_eq (by rw [Mix.grid_succ]; ring)⟩

lemma twice_eq {F : World → Mark → Mark → ℝ≥0∞} (hm : jointM F) (hz : ∀ ω p, F ω p p = 0) :
    pairs a F = ∫⁻ p, ∫⁻ q, twice a p q univ F ∂intensity a ∂intensity a := by
  rw [pairs_eq _ hm hz]
  exact lintegral_congr fun _ => lintegral_congr fun _ => lintegral_congr fun _ => by
    rw [yes (mem_univ _),one_mul]

lemma twice_claim (U a d μ B K H c) (ht : p.1 < q.1) :
    twice a p q univ (claim U a d μ B K H c) =
      fee H a U (sep p q) * atEnd U a d μ B K c p q univ := by
  rw [atEnd,← lintegral_const_mul' _ _ (fee_finite H a U (sep p q))]
  refine lintegral_congr fun ω => ?_
  rw [claim,price_eq _ _ ht,yes (mem_univ ω),one_mul,and_iff_right (mem_univ ω)]
  rfl

theorem charge_pairs (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    pairs a (bothHit U a d μ B K H c) ≤ pairs a (claim U a d μ B K H c) := by
  rw [twice_eq (mbothHit _ _ _ _ _ _ _ hs.hj) (bothHit_zero _ _ _ _ _ _ _ _),
    twice_eq (mclaim ..) (claim_zero _ _ _ _ _ _ _ _)]
  refine lintegral_mono_ae ?_
  filter_upwards [two_paths hs.ha hs.hd.1 μ U.j] with p hp
  by_cases hv : eligible a U.j p
  · refine lintegral_mono_ae ?_
    filter_upwards [hp hv] with q hq
    by_cases h : eligible a U.j q ∧ p.1 < q.1
    · obtain ⟨i,hr,hr'⟩ := shell hv h.1 h.2
      rw [twice_claim _ _ _ _ _ _ _ _ h.2,
        ← transfer_end hs h.1 h.2 (hq h.1 h.2) MeasurableSet.univ]
      exact tested_joint hs h.1 h.2 (hq h.1 h.2) MeasurableSet.univ hc (sep_pos h.2) hr hr'
    refine lintegral_mono fun ω => ?_
    rw [yes (mem_univ ω),bothHit,no (fun he => h ⟨(accepted_offer he.2.2.1).1,he.1⟩),mul_zero]
    exact zero_le
  refine lintegral_mono fun q => lintegral_mono fun ω => ?_
  rw [yes (mem_univ ω),bothHit,no (fun he => hv (accepted_offer he.2.1.1).1),mul_zero]
  exact zero_le

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.shell
#print axioms StableHeat.Cut.Concentration.twice_claim
#print axioms StableHeat.Cut.Concentration.charge_pairs

