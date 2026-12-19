import checks.ReadSuccess

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

lemma spatial (G : Couple a d u.1 u.2 m) (hp : Pin u.1 u.2 m x) (hC : 64 ≤ H.C) :
    Likely (biased a d u.1 u.2 m) (1/10) (fun w => ∀ i q,
      covered x (grid i) (walk a d u w (checkTime 0 (H.span i) q))) := by
  let _ := G.prob
  have h := pinned_cutoff G hp
  have ht (i : ℕ) (q : ℚ) : checkTime 0 (H.span i) q ∈ Icc (0:ℝ) 1 :=
    Icc_subset_Icc_right ((H.range i).2.trans (by norm_num)) (check_mem (H.range i).1 q)
  have hs : ∀ᵐ w ∂biased a d u.1 u.2 m, ∀ i q,
      0 < net (walk a d u w (checkTime 0 (H.span i) q)) ∧
      normalizedPositive (state a d u.1) (state a d u.2) (sqMark x)
        (checkTime 0 (H.span i) q) w < ∞ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun q =>
      (h.positive _ (ht i q)).and (h.finite2 (ht i q))
  apply (h.windows H.time hC).lift
  filter_upwards [h.ordered,hs] with w ho hw hm i q
  have hor : Ordered (walk a d u w (checkTime 0 (H.span i) q)) := ho _ (ht i q)
  refine (covered_iff hor).mpr (from_moment (grid_pos i) hor (hw i q).1 ?_ ?_)
  · simpa only [normalized_eq] using! (hw i q).2
  · simpa only [moment2,normalized_eq] using! hm i q

lemma tilted (G : Couple a d u.1 u.2 m) (hp : Pin u.1 u.2 m x) (hC : 64 ≤ H.C)
    (hl : Likely (biased a d u.1 u.2 m) (1/5) (LowerPath (excess a d u.1 u.2) j H.β H.z))
    (hk : Likely (biased a d u.1 u.2 m) (1/10)
      (fun w => excess a d u.1 u.2 (horizon j) w ≤ H.K)) :
    Likely (biased a d u.1 u.2 m) (2/5) (fun w => w ∈ success H j a d x u) := by
  let _ := G.prob
  refine (((hl.and hk).and (spatial G hp hC)).weaken (by norm_num)).mono ?_
  exact fun w hw => ⟨fun q => hw.1.1 _ (check_mem (horizon_mem j).1 q),hw.1.2,hw.2⟩

/-- Single-mark estimate in the independent continuation law. Includes
the exact 3/5 bound under the biased law. -/
theorem single (G : Couple a d u.1 u.2 m) (hp : Pin u.1 u.2 m x) (hC : 64 ≤ H.C)
    (hj : 1 ≤ j)
    (hl : Likely (biased a d u.1 u.2 m) (1/5) (LowerPath (excess a d u.1 u.2) j H.β H.z))
    (hk : Likely (biased a d u.1 u.2 m) (1/10)
      (fun w => excess a d u.1 u.2 (horizon j) w ≤ H.K)) :
    3/5 ≤ (biased a d u.1 u.2 m).real (success H j a d x u) ∧
    (base a).real (success H j a d x u) ∈ Icc (3/(5*H.K)*m) (1/H.z*m) := by
  let _ := G.prob
  have hs := read H hj a d x u
  have hh := (flow a).le _ _ hs
  have ht := horizon_mem j
  have hi := (G.int ht.1).integrableOn (s := success H j a d x u)
  have hu := (tilted G hp hC hl hk).lower
  rw [ofPred_mem_eq,show (1:ℝ)-2/5=3/5 by norm_num] at hu
  refine ⟨hu,?_,?_⟩
  · rw [G.event ht hs,le_div_iff₀ G.pos] at hu
    have h := hu.trans (setIntegral_mono_on hi (integrable_const H.K) hh
      (fun _ hw => (terminal hw).2))
    rw [setIntegral_const,smul_eq_mul] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num) H.hk)]
    linarith only [h]
  · have h := (setIntegral_mono_on (integrable_const H.z) hi hh
      (fun _ hw => (terminal hw).1)).trans
        ((setIntegral_le_integral (G.int ht.1) (G.nn _)).trans_eq (G.mean ht.1))
    rw [setIntegral_const,smul_eq_mul] at h
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ H.hz]
    exact h

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.spatial
#print axioms StableHeat.Cut.Concentration.tilted
#print axioms StableHeat.Cut.Concentration.single

