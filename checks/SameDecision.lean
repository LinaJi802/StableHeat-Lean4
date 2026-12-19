import checks.TurnByConditioning
import StableHeat.Randomized.Invariant

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

lemma SameSite.offer_iff (h : SameSite a U.j p q) (d μ ω u) :
    offer U a d μ ω u p ↔ offer U a d μ ω u q := by
  rw [offer,offer,and_iff_right h.left,and_iff_right h.right,index_time _ _ _ h.time,
    chance,chance,ite_eq_left h.left,ite_eq_left h.right,h.time,h.space]

lemma SameSite.accepted_iff (h : SameSite a U.j p q) (d μ C K ω u) :
    accepted U a d μ C K ω u p ↔ accepted U a d μ C K ω u q := by
  have he : ∀ r, price C (weight a U.j) r p = price C (weight a U.j) r q := by
    intro r
    unfold price sep
    rw [h.time,h.space]
  rw [accepted,accepted,index_time _ _ _ h.time,stage,stage,h.offer_iff]
  simp_rw [he]

def readDecision (U : Rule) (a d : ℝ) (μ : State) (C K : ℝ) (u : Coins)
    (r : Punctured) :=
  accepted U a d μ C K r.1 u (r.2.1,r.2.2,radius a U.j)

lemma readDecision_meas (U a d μ C K u) :
    MeasurableSet {r | readDecision U a d μ C K u r} :=
  maccepted _ _ _ _ _ _ measurable_fst measurable_const
    (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))

lemma readDecision_eq (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i) :
    ∀ᵐ ω ∂arrivalLaw a U.j i, ∀ u, readDecision U a d μ C K u (masked a U.j i ω) ↔
      accepted U a d μ C K ω u (pick a U.j i ω) := by
  filter_upwards [ae_restrict_mem (moccurs a U.j i),ae_restrict_of_ae (candidates ha U.j),
    ae_restrict_of_ae (candidates_restore a U.j)] with ω ho hc hr u
  obtain ⟨S,h⟩ := hc
  obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
  have hs : SameSite a U.j p (p.1,p.2.1,radius a U.j) := by
    refine ⟨h.hit hp,⟨(h.hit hp).1,?_⟩,rfl,rfl⟩
    rw [fullBand_eq (zero_lt_one.trans ha.1)]
    exact ⟨le_rfl,by linarith [radius_pos a U.j]⟩
  have he := accepted_before U a d μ C K (wipe p.1 ω) u (p := p) (q := p) le_rfl
  rw [hr S h p hp] at he
  rw [masked,h.pick_eq hp hi,he,hs.accepted_iff]
  rfl

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.SameSite.offer_iff
#print axioms StableHeat.Selection.Randomized.SameSite.accepted_iff
#print axioms StableHeat.Selection.Randomized.readDecision_meas
#print axioms StableHeat.Selection.Randomized.readDecision_eq

