import checks.RankedReading

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

def massNow (U : Rule) (a d : ℝ) (μ : State) (o : Outcome) (p q : Mark) :=
  net (branches a d μ U.j o.1 p (min (q.1-p.1) (horizon U.j)))

def newMass (U : Rule) (a d : ℝ) (μ : State) (o : Outcome) (_p q : Mark) :=
  U.massAt a d μ o.1 q

def lastMass (U : Rule) (a d : ℝ) (μ : State) (o : Outcome) (p _q : Mark) :=
  earned a d μ U.j o.1 p

lemma massNow_read (U a d μ) : EarlyValue a (massNow U a d μ) := by
  refine ⟨mnet (mcurve _ _ _ _ (mwipe measurable_snd.fst.fst measurable_fst.fst)
    measurable_snd.fst ((measurable_snd.snd.fst.sub measurable_snd.fst.fst).min measurable_const)),?_⟩
  intro o p q r hp hq
  have hr : p.1 + min (q.1-p.1) (horizon U.j) < r.1 := by
    linarith only [hq,min_le_left (q.1-p.1) (horizon U.j)]
  simp only [massNow,insertPoint,branches,curve,wipe_insert,ite_eq_right (hp.trans hq).ne',
    mark_comm a (wipe p.1 o.1) r (hiPoint a U.j p),mark_comm a (wipe p.1 o.1) r (loPoint a U.j p),
    Cut.state_before _ _ _ _ _ _ hr]

lemma newMass_read (U a d μ) : EarlyValue a (newMass U a d μ) := by
  refine ⟨U.mmassAt _ _ _ measurable_fst.fst measurable_snd.snd,?_⟩
  intro o p q r _ hq
  simp only [newMass,insertPoint,Rule.massAt,wipe_insert,ite_eq_right hq.ne',
    Selection.pre,Cut.density,Cut.limit_before _ _ _ _ _ _ _ hq.le]

lemma lastMass_meas (U a d μ) : BorelValue (lastMass U a d μ) :=
  mearned _ _ _ _ measurable_fst.fst measurable_snd.fst

/-- The first comparison takes the original second mark, even when
the two marks are very close. It freezes at its own deadline. -/
theorem massNow_insert (h : TwoPaths a d μ U.j ω p q) (c : Coins) :
    massNow U a d μ (mark a (mark a ω p) q,c) p q = net (stopped a d μ U.j p q ω) := by
  simp only [massNow,branches,h.early,stopped]

lemma newMass_insert (h : TwoPaths a d μ U.j ω p q) (c : Coins) :
    newMass U a d μ (mark a (mark a ω p) q,c) p q = net (laterSeed a d μ U.j ω p q) := by
  simp only [newMass,Rule.massAt,h.late,laterSeed,net_seed,Selection.credit]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.massNow_read
#print axioms StableHeat.Cut.Ranked.newMass_read
#print axioms StableHeat.Cut.Ranked.lastMass_meas
#print axioms StableHeat.Cut.Ranked.massNow_insert
#print axioms StableHeat.Cut.Ranked.newMass_insert

