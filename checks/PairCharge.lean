import checks.JointRequirement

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

/-- Both acceptances are read after inserting the two points. -/
def together (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (c : Coins) (p q : Mark) (ω : World) :=
  accepted U a d μ B K (mark a (mark a ω p) q) c p ∧
  accepted U a d μ B K (mark a (mark a ω p) q) c q

def fee (H : Target) (a : ℝ) (U : Rule) (r : ℝ) :=
  ENNReal.ofReal (pairRate H a (relax U.H)) *
    ENNReal.ofReal (Selection.weight a U.j * r^(-H.power))

lemma fee_finite (H a U r) : fee H a U r ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def requiredSet (H : Target) (a d : ℝ) (j : ℕ) (p q : Mark) (i : ℕ) (V : TwoSeeds) :=
  necessary H a d p.2.1 q.2.1 (q.1-p.1) (horizon j) i V.1 V.2

def requiredFlag (H : Target) (a d : ℝ) (j : ℕ) (p q : Mark) (i : ℕ) (V : TwoSeeds) (w : World) :=
  flag (w ∈ requiredSet H a d j p q i V)

lemma mrequiredFlag (H a d j p q i) : Measurable (uncurry (requiredFlag H a d j p q i)) := by
  apply mflag
  change MeasurableSet {z : TwoSeeds × World | z.2 ∈ ⋃ n,
    (levelUp H n).need a d p.2.1 q.2.1 (q.1-p.1) (horizon j) i z.1.1 z.1.2}
  simp only [mem_iUnion,ofPred_exists]
  exact MeasurableSet.iUnion fun n => (levelUp H n).mneed a d _ _ _ _ _
    measurable_fst.fst measurable_fst.snd measurable_snd

theorem TwoPaths.charge (h : TwoPaths a d μ U.j ω p q)
    (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hb : together U a d μ B K c p q ω)
    (hr : 0 < r) (hdist : grid i < sep p q) (hr' : r ≤ 2*grid i) :
    (∫⁻ w, requiredFlag H a d U.j p q i (observed a d μ U.j p q ω) w ∂base a) ≤
      fee H a U r * ENNReal.ofReal (net (stopped a d μ U.j p q ω)) := by
  have hv := h.later_bound hs hc hb.2
  have he := necessary_bound H hs.ha hs.hd.1 h.ordered hv.1 (horizon_long hs.hj)
    (sub_nonneg.mpr h.ht.le) (x := p.2.1) (y := q.2.1) hdist
  have hf := H.shell_bound hr hr' measureReal_nonneg he
  have hp := mul_pos H.factor_pos (rpow_pos_of_pos hr (-H.power))
  have hn := mul_pos (Selection.weight_pos a U.j) (rpow_pos_of_pos hr (-H.power))
  have hm : MeasurableSet (requiredSet H a d U.j p q i (observed a d μ U.j p q ω)) :=
    MeasurableSet.iUnion fun n => (levelUp H n).mneed a d _ _ _ _ _
      measurable_const measurable_const measurable_id'
  unfold requiredFlag
  rw [flag_integral _ (I := fun w => w ∈ requiredSet H a d U.j p q i
      (observed a d μ U.j p q ω)) hm,ofPred_mem_eq,fee,
      ← ENNReal.ofReal_mul (pairRate_pos ..).le,
      ← ENNReal.ofReal_mul (mul_pos (pairRate_pos ..) hn).le,
      ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (mul_nonneg (mul_pos (pairRate_pos ..) hn).le h.ordered.nn)]
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv.2 h.ordered.nn) hp.le).trans_eq ?_)
  unfold pairRate
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.mrequiredFlag
#print axioms StableHeat.Cut.Concentration.TwoPaths.charge

