import checks.TurnByConditioning
import checks.UniformTrials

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

/-- Success at candidate number i, with zero-based time order. -/
def rankHit (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i : ℕ) (z : Outcome) :=
  occurs a U.j i z.1 ∧ hit U a d μ B K H z.2 z.1 (pick a U.j i z.1)

lemma mrankHit (a d μ B K H i) (hj : 1 ≤ U.j) :
    MeasurableSet {z | rankHit U a d μ B K H i z} :=
  (measurable_fst (moccurs ..)).inter
    (mhit _ _ _ _ _ _ hj measurable_fst measurable_snd ((mpick ..).comp measurable_fst))

lemma rank_at (h : Candidates a U.j ω S) (hp : p ∈ S) (hi : index a U.j ω p = i) (d μ B K H c) :
    rankHit U a d μ B K H i (ω,c) ↔ hit U a d μ B K H c ω p := by
  simp only [rankHit,h.pick_eq hp hi,and_iff_right ((h.occurs_iff i).mpr ⟨p,hp,hi⟩)]

lemma rank_sum (h : Candidates a U.j ω S) (d μ B K H c) :
    countS U a d μ B K H (ω,c) =
      ∑' i, flag (rankHit U a d μ B K H i (ω,c)) := by
  rw [tsum_eq_sum (s := Finset.range S.card) (fun i hi => no (fun he =>
    hi (Finset.mem_range.mpr ((h.occurs_lt _).mp he.1)))),← h.enum,
    Finset.sum_image (show InjOn (index a U.j ω) S from fun _ hp _ hq => h.index_unique hp hq)]
  change (∫⁻ p, flag (hit U a d μ B K H c ω p) ∂N ω) = _
  rw [h.total (fun p hn => of_not_not fun he => hn (no (fun hp => he (accepted_offer hp.1).1)))]
  exact Finset.sum_congr rfl fun p hp => (flag_eq (rank_at h hp rfl ..)).symm

lemma replace_hit (ha : 0 < a) (hp : eligible a U.j p) (hr : mark a (wipe p.1 ω) p = ω)
    (d μ B K H c) :
    hit U a d μ B K H c (replaceOne a U.j ω p) (mate a U.j p) ↔ hit U a d μ B K H c ω p := by
  have he := congrArg (wipe p.1) hr
  rw [wipe_current] at he
  have hw : wipe (mate a U.j p).1 (replaceOne a U.j ω p) = wipe p.1 ω :=
    (wipe_current ..).trans he
  obtain ⟨h₁,h₂,_⟩ := full_pair ha hp
  rw [hit,hit,accepted_replace ha hp hr,branches,branches,hw]
  have hk : curve a d μ U.j (wipe p.1 ω) (mate a U.j p) = curve a d μ U.j (wipe p.1 ω) p := by
    unfold curve
    rw [h₁,h₂]
    rfl
  rw [hk]
  rfl

theorem rank_invariant (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K H i) :
    ∀ᵐ z ∂sample a, rankHit U a d μ B K H i (Randomized.T a U.j i z) ↔ rankHit U a d μ B K H i z := by
  have ha' := zero_lt_one.trans ha.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j),
    Measure.quasiMeasurePreserving_fst.ae (candidates_restore a U.j),
    Measure.quasiMeasurePreserving_fst.ae ((turn_by_conditioning ha U.j i).quasiMeasurePreserving.ae
      (candidates ha U.j))] with z hw hr hv
  rcases z with ⟨ω,c⟩
  obtain ⟨S,h⟩ := hw
  obtain ⟨V,hv⟩ := hv
  change rankHit U a d μ B K H i (turn a U.j i ω,c) ↔ _
  by_cases ho : occurs a U.j i ω
  · obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
    have he := hr S h p hp
    have hh := h.hit hp
    have ht := h.turn_eq hp hi
    change Candidates a U.j (turn a U.j i ω) V at hv
    rw [ht] at hv
    have hm := replace_mem ha' hh hv
    have hk : index a U.j (replaceOne a U.j ω p) (mate a U.j p) = i := by
      rw [index_replace _ _ he hh (mate_eligible ha' hh),
        index_time _ _ _ (p := mate a U.j p) (q := p) rfl,hi]
    rw [ht,rank_at hv hm hk,rank_at h hp hi,replace_hit ha' hh he]
  rw [turn,ite_eq_right ho]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.rank_sum
#print axioms StableHeat.Cut.Concentration.replace_hit
#print axioms StableHeat.Cut.Concentration.rank_invariant

