import checks.RankCoupling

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

lemma coupledAt_curve (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hp : eligible a j (pick a j i ω))
    (hg : Good a d μ (removeRank a j i ω).2)
    (hv : future a (pick a j i ω).1 (removeRank a j i ω).2 = future a (pick a j i ω).1 ω)
    (hr : let z := removeRank a j i ω
          Cut.Continuation a d μ z.2 z.1.1 (Cut.state a d μ z.1.1 z.2) (future a z.1.1 z.2)) :
    ∀ r ≥ 0, coupledAt a d μ j i ω r =
      curve a d μ j (removeRank a j i ω).2 (pick a j i ω) r := by
  obtain ⟨h₁,h₂⟩ := full_size (zero_lt_one.trans ha.1) hp
  have ht := positive_time (p := pick a j i ω) hp
  have R := hr.jump hg hd.le ht (pick a j i ω).2.1 (h₁.le.trans h₂)
  have R' := hr.jump hg hd.le ht (pick a j i ω).2.1 h₁.le
  intro r hr₀
  unfold coupledAt
  dsimp only [removeRank] at hv ⊢
  rw [← hv]
  exact Prod.ext (R.state_eq hr₀).symm (R'.state_eq hr₀).symm

/-- At this rank the two actual paths are exactly the two solutions from
the recorded initial measures. The orientation is the same for every age. -/
theorem shared_at_rank (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ j i) :
    ∀ᵐ ω ∂arrivalLaw a j i,
      BothOrientations (coupledAt a d μ j i ω) (statesAt a d μ j i ω) ∧
      (∀ r ≥ 0, Ordered (coupledAt a d μ j i ω r)) ∧
      future a (pick a j i ω).1 (turn a j i ω) = future a (pick a j i ω).1 ω := by
  filter_upwards [removed_input ha hd μ j i,ae_restrict_mem (moccurs a j i),
    ae_restrict_of_ae (candidates ha j),ae_restrict_of_ae (candidates_restore a j),
    ae_restrict_of_ae (Cut.good ha hd μ),
    ae_restrict_of_ae ((turn_by_conditioning ha j i).quasiMeasurePreserving.ae (Cut.good ha hd μ))]
    with ω h ho hc hs h₀ h₁
  obtain ⟨S,hc⟩ := hc
  have ht := zero_lt_one.trans ha.1
  obtain ⟨hp,hv,hf,he⟩ := ranked_alternatives ht hc ho (hs S hc)
  have hr := coupledAt_curve ha hd hp h.1 hv h.2
  have he' : Good a d μ (mark a (removeRank a j i ω).2 (hiPoint a j (pick a j i ω))) ∧
      Good a d μ (mark a (removeRank a j i ω).2 (loPoint a j (pick a j i ω))) := by
    rcases he with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨e.symm ▸ h₀,f.symm ▸ h₁⟩
    exact ⟨e.symm ▸ h₁,f.symm ▸ h₀⟩
  refine ⟨?_,fun r ht' => ?_,hf⟩
  · rcases he with ⟨e,f⟩|⟨e,f⟩
    · left
      intro r hk
      erw [hr r hk,curve,e,f]
      rfl
    right
    intro r hk
    erw [hr r hk,curve,e,f]
    rfl
  rw [hr r ht']
  exact full_order ht hd.le hp he'.1 he'.2 r

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.coupledAt_curve
#print axioms StableHeat.Selection.Randomized.shared_at_rank

