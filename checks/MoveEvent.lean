import checks.TurnByConditioning
import checks.InvisibleTurn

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

def known (r : ℝ) (F : World → ℝ) :=
  ∀ ⦃w v : World⦄, restrictNoise r w = restrictNoise r v → F w = F v

def deviation (a : ℝ) (μ : State) (d : ℝ) (H : Target) (F : World → ℝ) :=
  {w | displacement H/2 ≤ |Area.cutoff a μ d w - F w|}

variable {F : World → ℝ} {D : Set World}

lemma mdeviation (a μ d H) (hf : Measurable F) :
    MeasurableSet (deviation a μ d H F) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp ((Area.mcutoff ..).sub hf))

lemma triangle {x y z : ℝ} (h : b ≤ |x-y|) : b/2 ≤ |y-z| ∨ b/2 ≤ |x-z| := by
  by_contra! hn
  have he := abs_sub_le x z y
  rw [abs_sub_comm z y] at he
  linarith only [he,h,hn.1,hn.2]

lemma rank_moves (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hj : 2 ≤ U.j)
    (hr : 2*radius a U.j ≤ r) (hf : known r F) (μ B K H i) :
    ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ deviation a μ d H F ∨ (Randomized.T a U.j i z).1 ∈ deviation a μ d H F := by
  filter_upwards [rank_displaced ha hd hj μ B K H i,
    Measure.quasiMeasurePreserving_fst.ae (invisible ha hr i)] with z hz hv he
  rcases triangle (z := F z.1) (hz he) with h|h
  · exact .inl h
  rw [← hf hv] at h
  exact .inr h

lemma rank_split_of_invariant (ha : a ∈ Ioo (1:ℝ) 2) (hj : 1 ≤ U.j) (hD : MeasurableSet D)
    (hi : ∀ᵐ z ∂sample a, rankHit U a d μ B K H i (Randomized.T a U.j i z) ↔ rankHit U a d μ B K H i z)
    (h : ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ D ∨ (Randomized.T a U.j i z).1 ∈ D) :
    (∫⁻ z, flag (rankHit U a d μ B K H i z) ∂sample a) ≤
      2 * ∫⁻ z, flag (z.1 ∈ D) * flag (rankHit U a d μ B K H i z) ∂sample a := by
  let f := fun z : Outcome => flag (z.1 ∈ D) * flag (rankHit U a d μ B K H i z)
  have hm : Measurable f :=
    (mflag (measurable_fst hD)).mul (mflag (mrankHit _ _ _ _ _ _ _ hj))
  change _ ≤ 2 * ∫⁻ z, f z ∂sample a
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl ((T_by_conditioning ha U.j i).lintegral_comp hm).le)
  rw [← lintegral_add_left hm]
  refine lintegral_mono_ae ?_
  filter_upwards [h,hi] with z hz ht
  by_cases he : rankHit U a d μ B K H i z
  · rcases hz he with hd|hd
    · refine le_add_right ?_
      unfold f; rw [yes hd,one_mul]
    refine le_add_left ?_
    unfold f; rw [yes hd,one_mul,flag_eq ht]
  rw [no he]
  exact zero_le

lemma rank_split (ha : a ∈ Ioo (1:ℝ) 2) (hj : 1 ≤ U.j) (hD : MeasurableSet D)
    (h : ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ D ∨ (Randomized.T a U.j i z).1 ∈ D) :
    (∫⁻ z, flag (rankHit U a d μ B K H i z) ∂sample a) ≤
      2 * ∫⁻ z, flag (z.1 ∈ D) * flag (rankHit U a d μ B K H i z) ∂sample a :=
  rank_split_of_invariant ha hj hD (rank_invariant ha U d μ B K H i) h

theorem split_given_invariance (ha : a ∈ Ioo (1:ℝ) 2) (hj : 1 ≤ U.j) (hD : MeasurableSet D)
    (hi : ∀ i, ∀ᵐ z ∂sample a, rankHit U a d μ B K H i (Randomized.T a U.j i z) ↔ rankHit U a d μ B K H i z)
    (h : ∀ i, ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ D ∨ (Randomized.T a U.j i z).1 ∈ D) :
    (∫⁻ z, countS U a d μ B K H z ∂sample a) ≤
      2 * ∫⁻ z, flag (z.1 ∈ D) * countS U a d μ B K H z ∂sample a := by
  let f := fun i z => flag (rankHit U a d μ B K H i z)
  have hm i : Measurable (f i) := mflag (mrankHit _ _ _ _ _ _ _ hj)
  have hg i : Measurable fun z => flag (z.1 ∈ D) * f i z :=
    (mflag (measurable_fst hD)).mul (hm i)
  have he : ∀ᵐ z ∂sample a, countS U a d μ B K H z = ∑' i, f i z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with z hz
    obtain ⟨S,hS⟩ := hz
    exact rank_sum hS d μ B K H z.2
  have he' : ∀ᵐ z ∂sample a, flag (z.1 ∈ D) * countS U a d μ B K H z =
      ∑' i, flag (z.1 ∈ D) * f i z := he.mono fun _ hw => by rw [hw,ENNReal.tsum_mul_left]
  rw [lintegral_congr_ae he,lintegral_congr_ae he',lintegral_tsum (fun i => (hm i).aemeasurable),
    lintegral_tsum (fun i => (hg i).aemeasurable),← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => rank_split_of_invariant ha hj hD (hi i) (h i)

theorem split_rankwise (ha : a ∈ Ioo (1:ℝ) 2) (hj : 1 ≤ U.j) (hD : MeasurableSet D)
    (h : ∀ i, ∀ᵐ z ∂sample a, rankHit U a d μ B K H i z →
      z.1 ∈ D ∨ (Randomized.T a U.j i z).1 ∈ D) :
    (∫⁻ z, countS U a d μ B K H z ∂sample a) ≤
      2 * ∫⁻ z, flag (z.1 ∈ D) * countS U a d μ B K H z ∂sample a :=
  split_given_invariance ha hj hD (rank_invariant ha U d μ B K H) h

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.rank_moves
#print axioms StableHeat.Cut.Concentration.rank_split_of_invariant
#print axioms StableHeat.Cut.Concentration.split_given_invariance
#print axioms StableHeat.Cut.Concentration.rank_split
#print axioms StableHeat.Cut.Concentration.split_rankwise

