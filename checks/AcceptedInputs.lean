import checks.RankedSharedFuture

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)

abbrev beforeState (r : Snapshot) : State := r.2.2.2.1
abbrev seedOf (r : Snapshot) : States := r.2.2.2.2
abbrev firstMass (r : Snapshot) := net (seedOf r)
abbrev acceptedLaw (U : Rule) (a d : ℝ) (μ : State) (C K : ℝ) (i : ℕ) :=
  (sample a).restrict (acceptedIndex U a d μ C K i)

structure Starts (a d : ℝ) (U : Rule) (r : Snapshot) : Prop where
  couple : Cut.Couple a d (seedOf r).1 (seedOf r).2 (firstMass r)
  pin : Growth.Pin (seedOf r).1 (seedOf r).2 (firstMass r) r.1.2.1
  mass_bounds : firstMass r ∈ Icc (lowerJump a (relax U.H) * weight a U.j)
      (major a (relax U.H) * weight a U.j)
  preceding : beforeState r ∈ U.K ∧ mass (beforeState r) ≤ (relax U.H).c₃
  added : ∃ y ∈ Icc 0 (major a (relax U.H) * weight a U.j),
    (seedOf r).2 = Cut.place (beforeState r) r.1.2.1 y

lemma Starts.bounded {r : Snapshot} (h : Starts a d U r) :
    mass (seedOf r).2 ≤ (relax U.H).c₃ + major a (relax U.H) ∧
    mass (seedOf r).1 ≤ (relax U.H).c₃ + 2*major a (relax U.H) := by
  obtain ⟨y,hy,he⟩ := h.added
  have hf := h.couple.init
  have hb := mul_le_of_le_one_right (major_pos a (relax U.H)).le (weight_le h.couple.ha U.j)
  have hg : mass (seedOf r).2 = mass (beforeState r) + y := by rw [he,Cut.place_mass _ _ hy.1]
  constructor <;> linarith [h.preceding.2,h.mass_bounds.2,hy.2]

lemma Conditions.starts (hs : Conditions a d C K U) (μ i) :
    ∀ᵐ v ∂acceptedLaw U a d μ C K i, Starts a d U (information U a d μ i v) := by
  filter_upwards [ae_restrict_mem (acceptedIndex_meas U a d μ C K i),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae in_range)] with v hv hu
  let p := pick a U.j i v.1
  let w := wipe p.1 v.1
  have hp : accepted U a d μ C K v.1 v.2 p := hv.2
  obtain ⟨he,hp'⟩ := chance_pos (offer_pos hu (accepted_offer hp))
  have ⟨_,h₂,h₃⟩ := injection_bounds hs.ha hs.hd (pre_nn ..) hp'.1.1 he.2
  have h₁ : 0 < credit a d μ U.j w p := hs.gain_pos hu hp
  have hm : firstMass (information U a d μ i v) = credit a d μ U.j w p := net_seed ..
  constructor
  · rw [hm]; exact seed_couple hs.ha hs.hd.1 h₁
  · rw [hm]; exact seed_pin h₁
  · rw [hm]; exact h₂
  · exact ⟨hp'.2,hp'.1.2.1⟩
  refine ⟨deposit a d μ U.j w p,⟨Cut.J_nn ..,h₃⟩,?_⟩
  exact congrArg Prod.snd (seed_eq a d μ U.j w p)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Starts.bounded
#print axioms StableHeat.Selection.Randomized.Conditions.starts

