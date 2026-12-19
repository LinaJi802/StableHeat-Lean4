import checks.CandidateClockValue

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

def component (a : ℝ) (j k : ℕ) (t : ℝ) (f : Mark → ℝ) (w : World) :=
  (through a j k t w (fun p => ENNReal.ofReal (f p))).toReal -
  (through a j k t w (fun p => ENNReal.ofReal (-f p))).toReal

lemma component_read (a j k t) {f : Mark → ℝ} (hf : Measurable f) :
    Measurable[flow a t] (component a j k t f) :=
  (through_read _ _ _ _ hf.ennreal_ofReal).ennreal_toReal.sub
    (through_read _ _ _ _ hf.neg.ennreal_ofReal).ennreal_toReal

def pickBy (a : ℝ) (j k : ℕ) (t : ℝ) (w : World) : Mark :=
  (component a j k t Prod.fst w, component a j k t (fun p => p.2.1) w,
    component a j k t (fun p => p.2.2) w)

lemma pickBy_read (a j k t) : Measurable[flow a t] (pickBy a j k t) :=
  (component_read _ _ _ _ measurable_fst).prodMk
    ((component_read _ _ _ _ measurable_snd.fst).prodMk
      (component_read _ _ _ _ measurable_snd.snd))

lemma pickBy_meas (a j k t) : Measurable (pickBy a j k t) :=
  (pickBy_read ..).mono ((flow a).le _) le_rfl

lemma pickBy_mark (a j k w) (hp : t < p.1) :
    pickBy a j k t (mark a w p) = pickBy a j k t w := by
  simp only [pickBy,component,fun F => through_mark a j k w F hp]

lemma pickBy_eq (h : Candidates a j w S) (ht : w ∈ seen a j k t) :
    pickBy a j k t w = pick a j k w := by
  obtain ⟨_,hq⟩ := (seen_iff h k t).mp ht
  have he (F : Mark → ℝ≥0∞) : through a j k t w F = collect a j k w F := by
    rw [through,h.collect_pick k,h.collect_pick k,yes hq,one_mul]
  simp only [pickBy,component,he,pick,Randomized.coord]

lemma seen_mark (a j k w) (hp : t < p.1) : mark a w p ∈ seen a j k t ↔ w ∈ seen a j k t :=
  ((seen_read a j k t).2 w p hp)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.pickBy_read
#print axioms StableHeat.Cut.Ranked.pickBy_mark
#print axioms StableHeat.Cut.Ranked.pickBy_eq
#print axioms StableHeat.Cut.Ranked.seen_mark

