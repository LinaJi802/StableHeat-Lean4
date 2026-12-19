import checks.RightAndLeftLimits

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma restrict_pace (h : Paced T R D S) (ht : 0 ≤ t) (he : t ≤ T) :
    Paced t R D S := by
  obtain ⟨C,hC,A,ha,hh⟩ := h
  have hb := (abs_nonneg _).trans (hh t T ht he le_rfl).1
  exact ⟨C,hC,A,by linarith only [ha,hb],fun s r hs hr hu => hh s r hs hr (hu.trans he)⟩

lemma noise_variation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u : States) (hf : Mask f L)
    (ht : 0 ≤ T) :
    ∀ᵐ w ∂base a, ∃ R S, Paced T R (fun r => testedNoise a d u f r w) S := by
  have he μ := (good ha hd μ).and (income_aware ha hd μ ht 1).compensation.1
  filter_upwards [he u.1,he u.2] with w hi hj
  have hc := (hi.1.paced ha hd hf hi.2).sub (hj.1.paced ha hd hf hj.2)
  obtain ⟨R,hR⟩ := noise_paced (u := u) ha hd hi.1 hj.1 hf hc
  exact ⟨R,_,hR⟩

/-- Orthogonality is pathwise, simultaneously for every continuous path
and all sufficiently fine partitions. In particular it holds for the
paths of any continuous local martingale. -/
def PureJump (a : ℝ) (M : ℝ → World → ℝ) : Prop :=
  Martingale (fun t : ℝ≥0 => M t) (HalfLine.shorten (flow a)) (base a) ∧
    ∀ᵐ w ∂base a, M 0 w = 0 ∧ IsCadlag (fun t => M (max t 0) w) ∧
      ∀ T : ℝ, 0 ≤ T → BoundedVariationOn (fun r => M r w) (Icc 0 T) ∧
        OrthogonalToContinuous (fun r => M r w) T

theorem pure_jump_noise (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u : States) (hf : Mask f L) :
    PureJump a (testedNoise a d u f) := by
  refine ⟨tested_martingale ha hd u hf,?_⟩
  filter_upwards [good ha hd u.1,good ha hd u.2,ae_all_iff.mpr fun n : ℕ =>
    noise_variation ha hd u hf (Nat.cast_nonneg n)] with w hi hj hw
  refine ⟨noise_starts ..,noise_cadlag ha hd hi hj hf,fun T ht => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt T
  obtain ⟨_,_,hv⟩ := hw n
  have h := restrict_pace hv ht hn.le
  exact ⟨bounded_path_variation h,zero_with_continuous h⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.restrict_pace
#print axioms StableHeat.Cut.Concentration.noise_variation
#print axioms StableHeat.Cut.Concentration.pure_jump_noise

