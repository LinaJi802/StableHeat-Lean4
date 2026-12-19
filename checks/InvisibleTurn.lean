import checks.TurnByConditioning
import checks.AreaDisplacement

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

/-- Observe only the marks with last coordinate at least κ. -/
def visible (κ : ℝ) := {p : Mark | κ ≤ p.2.2}
lemma visible_meas (κ) : MeasurableSet (visible κ) :=
  measurableSet_le measurable_const measurable_snd.snd

def restrictNoise (κ : ℝ) (ω : World) := (N ω).restrict (visible κ)
lemma mrestrictNoise (κ : ℝ) : Measurable (restrictNoise κ) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [restrictNoise,Measure.restrict_apply hA]
  exact mN_eval (hA.inter (visible_meas _))

lemma unseen (ha : 0 < a) (hp : eligible a j p) (h : 2*radius a j ≤ r) (ω) :
    restrictNoise r (mark a ω p) = restrictNoise r ω := by
  have he := hp.2
  rw [fullBand_eq ha] at he
  have hn : p ∉ visible r := not_le.mpr (he.2.trans_le h)
  ext A hA
  rw [restrictNoise,restrictNoise,Measure.restrict_apply hA,Measure.restrict_apply hA,add_N,
    add_apply,Measure.dirac_apply' _ (hA.inter (visible_meas _)),indicator_of_notMem
      (show p ∉ A ∩ visible r from fun hm => hn hm.2),add_zero]

lemma replace_unseen (ha : 0 < a) (hp : eligible a j p) (h : 2*radius a j ≤ r)
    (hr : mark a (wipe p.1 ω) p = ω) :
    restrictNoise r (replaceOne a j ω p) = restrictNoise r ω := by
  refine (unseen ha (mate_eligible ha hp) h _).trans ?_
  exact (unseen ha hp h _).symm.trans (congrArg _ hr)

lemma invisible (ha : a ∈ Ioo (1:ℝ) 2) (h : 2*radius a j ≤ r) (i) :
    ∀ᵐ ω ∂base a, restrictNoise r (turn a j i ω) = restrictNoise r ω := by
  filter_upwards [candidates ha j,candidates_restore a j] with ω hv hr
  obtain ⟨S,hs⟩ := hv
  by_cases ho : occurs a j i ω
  · obtain ⟨p,hp,hi⟩ := (hs.occurs_iff i).mp ho
    rw [hs.turn_eq hp hi]
    exact replace_unseen (zero_lt_one.trans ha.1) (hs.hit hp) h (hr S hs p hp)
  rw [turn,ite_eq_right ho]

/-- Full shift in the integrated mass on Eᵢ, without conditioning on the
other proposals. The displacement constant is z·2^(-β)/4. -/
theorem rank_displaced (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hj : 2 ≤ U.j) (μ B K H i) :
    ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      displacement H ≤ |Area.cutoff a μ d (turn a U.j i z.1) - Area.cutoff a μ d z.1| := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j),
    Measure.quasiMeasurePreserving_fst.ae (candidates_restore a U.j),
    Measure.quasiMeasurePreserving_fst.ae (good ha hd μ),
    Measure.quasiMeasurePreserving_fst.ae ((turn_by_conditioning ha U.j i).quasiMeasurePreserving.ae
      (good ha hd μ))] with z hv hr hw hw' he
  obtain ⟨S,h⟩ := hv
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp he.1
  have hh := ((rank_at h hp hi d μ B K H z.2).mp he).2
  rw [h.turn_eq hp hi] at hw' ⊢
  exact area_replace (zero_lt_one.trans ha.1) hd.le hj (h.hit hp) (hr S h p hp) hw hw' hh

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.mrestrictNoise
#print axioms StableHeat.Cut.Concentration.replace_unseen
#print axioms StableHeat.Cut.Concentration.invisible
#print axioms StableHeat.Cut.Concentration.rank_displaced

