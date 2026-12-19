import checks.FullBandPaths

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

structure Setup (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (U : Rule) : Prop
    extends Conditions a d B K U where
  hj : 1 ≤ U.j
  env : Envelope a d μ B K H.β H.z U
  tail : Uniform a (major a (relax U.H)) H
  power : H.power < B

/-- Read both actual quantile replacements in the original configuration. -/
def branches (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  curve a d μ j (wipe p.1 ω) p

def earned (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p : Mark) :=
  net (branches a d μ j ω p (horizon j))

/-- Nonacceptance always makes the success event empty. -/
def hit (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target)
    (c : Coins) (ω : World) (p : Mark) :=
  accepted U a d μ B K ω c p ∧ recorded H U.j p.2.1 (branches a d μ U.j ω p)

def countS (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (z : Outcome) :=
  ∫⁻ p, flag (hit U a d μ B K H z.2 z.1 p) ∂N z.1

def terminalSum (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (z : Outcome) :=
  ∫⁻ p, flag (accepted U a d μ B K z.1 z.2 p) * ENNReal.ofReal (earned a d μ U.j z.1 p) ∂N z.1

lemma mearned (a d μ j) (hw : Measurable W) (hp : Measurable P) :
    Measurable fun e => earned a d μ j (W e) (P e) :=
  mnet (mcurve _ _ _ _ (mwipe hp.fst hw) hp measurable_const)

lemma mhit (a d μ B K H) (hj : 1 ≤ U.j) (hw : Measurable W) (hc : Measurable g)
    (hp : Measurable P) :
    MeasurableSet {e | hit U a d μ B K H (g e) (W e) (P e)} :=
  (maccepted _ _ _ _ _ _ hw hc hp).inter (mrecorded _ _
    (V := fun e => branches a d μ U.j (W e) (P e)) hp.snd.fst
    (fun _ _ => mcurve _ _ _ _ (mwipe hp.fst hw) hp measurable_const) hj)

lemma mcountS (a d μ B K H) (hj : 1 ≤ U.j) :
    Measurable (countS U a d μ B K H) :=
  mN measurable_fst (F := fun z : Outcome => fun p => flag (hit U a d μ B K H z.2 z.1 p))
    (mflag (mhit _ _ _ _ _ _ hj measurable_fst.fst measurable_fst.snd measurable_snd))

lemma mterminalSum (U a d μ B K) : Measurable (terminalSum U a d μ B K) :=
  mN measurable_fst (F := fun z : Outcome => fun p =>
    flag (accepted U a d μ B K z.1 z.2 p) * ENNReal.ofReal (earned a d μ U.j z.1 p))
    ((mflag (maccepted _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)).mul
      (mearned _ _ _ _ measurable_fst.fst measurable_snd).ennreal_ofReal)

lemma accepted_past (U a d μ B K c p) :
    MeasurableSet[flow a p.1] {ω | accepted U a d μ B K ω c p} :=
  ⟨maccepted _ _ _ _ _ _ measurable_id' measurable_const measurable_const,
    fun _ _ h => accepted_before _ _ _ _ _ _ _ _ h.le⟩

lemma recorded_congr (he : ∀ t, 0 ≤ t → X t = Y t) :
    recorded H j x X ↔ recorded H j x Y := by
  have h := horizon_mem j
  simp only [recorded,fun q => he _ (check_mem h.1 q).1,he _ h.1,
    fun i q => he _ (check_mem (H.range i).1 q).1]

lemma succeeds_congr (he : ∀ t, 0 ≤ t → X t = Y t) :
    succeeds H j x X ↔ succeeds H j x Y := by
  unfold succeeds
  rw [he _ (horizon_mem j).1]
  refine and_congr ?_ (and_congr_right fun _ => ?_)
  · exact forall_congr' fun _ => forall_congr' fun ht => by rw [he _ ht.1]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun ht => by rw [he _ ht.1]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.mcountS
#print axioms StableHeat.Cut.Concentration.mterminalSum
#print axioms StableHeat.Cut.Concentration.accepted_past

