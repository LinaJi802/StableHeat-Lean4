import checks.FullBandEvent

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

/-- Expectation on a test event A in the history of an arrival p.
Mecke's identity turns the integral over p into the sum over actual points. -/
def onArrival (a : ℝ) (p : Mark) (A : Set World) (F : World → Mark → ℝ≥0∞) :=
  ∫⁻ ω, flag (ω ∈ A) * F (mark a ω p) p ∂base a

def account (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (c : Coins) (ω : World) (p : Mark) :=
  flag (accepted U a d μ B K ω c p) * ENNReal.ofReal (U.massAt a d μ ω p)

def pay (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (c : Coins) (ω : World) (p : Mark) :=
  flag (accepted U a d μ B K ω c p) * ENNReal.ofReal (earned a d μ U.j ω p)

def point (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (c : Coins) (ω : World) (p : Mark) :=
  flag (hit U a d μ B K H c ω p)

lemma arrival_eq {F : World → Mark → ℝ≥0∞} (hf : Measurable (uncurry F)) :
    counts a F = ∫⁻ p, onArrival a p univ F ∂intensity a := by
  rw [counts_eq a hf]
  exact lintegral_congr fun _ => lintegral_congr fun _ => by rw [yes (mem_univ _),one_mul]

lemma account_at (U a d μ B K c p A) :
    onArrival a p A (account U a d μ B K c) =
    ∫⁻ ω, flag (ω ∈ A ∧ accepted U a d μ B K ω c p) *
      ENNReal.ofReal (net (Selection.seed a d μ U.j ω p)) ∂base a := by
  refine lintegral_congr_ae ?_
  filter_upwards [wipe_ae a p.1] with ω hw
  rw [account,flag_eq (accepted_before _ _ _ _ _ _ _ _ le_rfl),Rule.massAt,
    wipe_current,hw,net_seed,flag_and,mul_assoc]
  rfl

lemma at_future {A : Set World} {F : World → Mark → ℝ≥0∞} {φ : States → World → ℝ≥0∞}
    (hs : Setup a d μ B K H U) (c : Coins) (hm : MeasurableSet[flow a p.1] A)
    (hf : Measurable (uncurry φ))
    (hn : ∀ ω, ¬eligible a U.j p → F ω p = 0)
    (he : ∀ ω, wipe p.1 ω = ω →
      (∀ r ≥ 0, curve a d μ U.j ω p r = evolve a d (Selection.seed a d μ U.j ω p)
        r (future a p.1 ω)) →
      F (mark a ω p) p =
        flag (accepted U a d μ B K ω c p) * φ (Selection.seed a d μ U.j ω p) (future a p.1 ω)) :
    onArrival a p A F =
    ∫⁻ ω, flag (ω ∈ A ∧ accepted U a d μ B K ω c p) *
      (∫⁻ w, φ (Selection.seed a d μ U.j ω p) w ∂base a) ∂base a := by
  by_cases hp : eligible a U.j p
  · refine Eq.trans ?_ (future_weighted (positive_time hp).le
      (I := fun ω => ω ∈ A ∧ accepted U a d μ B K ω c p)
      (hm.inter (accepted_past ..)) (seed_past ..) hf)
    refine lintegral_congr_ae ?_
    filter_upwards [wipe_ae a p.1,full_start hs.ha hs.hd.1 μ hp] with ω hw hr
    rw [he ω hw hr,flag_and,mul_assoc]
  refine lintegral_congr fun ω => ?_
  rw [hn _ hp,mul_zero,no (fun h => hp (accepted_offer h.2).1),zero_mul]

lemma point_at {A : Set World} (hs : Setup a d μ B K H U) (c : Coins)
    (hm : MeasurableSet[flow a p.1] A) :
    onArrival a p A (point U a d μ B K H c) =
    ∫⁻ ω, flag (ω ∈ A ∧ accepted U a d μ B K ω c p) *
      base a (success H U.j a d p.2.1 (Selection.seed a d μ U.j ω p)) ∂base a := by
  let φ := fun u w => flag (w ∈ success H U.j a d p.2.1 u)
  have hf : Measurable (uncurry φ) := mflag (mrecorded H U.j
    (V := fun z : States × World => walk a d z.1 z.2) measurable_const
    (fun _ _ => mwalk _ _ measurable_fst measurable_snd measurable_const) hs.hj)
  refine (at_future hs c hm hf ?_ ?_).trans (lintegral_congr fun ω => congrArg₂ (· * ·) rfl ?_)
  rotate_left 2
  · exact flag_integral _ (I := fun w => w ∈ success H U.j a d p.2.1
      (Selection.seed a d μ U.j ω p)) (read _ hs.hj ..).1
  · exact fun _ hn => no (fun he => hn (accepted_offer he.1).1)
  intro ω hw hr
  unfold point hit branches
  rw [accepted_before _ _ _ _ _ _ _ _ le_rfl,wipe_current,hw,flag_and]
  exact congrArg₂ (· * ·) rfl (flag_eq (recorded_congr (Y :=
    walk a d (Selection.seed a d μ U.j ω p) (future a p.1 ω)) hr))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.account_at
#print axioms StableHeat.Cut.Concentration.at_future
#print axioms StableHeat.Cut.Concentration.point_at

