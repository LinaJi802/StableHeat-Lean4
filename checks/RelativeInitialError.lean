import checks.FreeInitialTrace

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

lemma Linear.Clip.rate_on (H : Linear.Clip V Q c) (hs : 0 < s) (T : ℝ) : RateOn s T V := by
  have hc := H.pos
  refine ⟨fun r hr => H.nn _ (hs.trans_le hr.1), k c s, (k_rate hc).nn _ hs,
    fun r hr x => (H.cap _ (hs.trans_le hr.1) _).trans ?_⟩
  unfold k size
  gcongr
  exact hr.1

lemma Linear.Clip.relative_error (H : Linear.Clip V Q c) (hu : Within Q u)
    (he : Evolves Q (insertPotential V u) u) (hs : 0 < s) (x) :
    |u s x - Q s x| ≤ (∫ r in 0..s, k c r) * Q s x := by
  rw [he s hs x,add_sub_cancel_left]
  exact (H.control hu).J_bound H.free (k_rate H.pos) hs x

lemma Linear.Clip.scale_start (H : Linear.Clip V Q c) (hu : Within Q u)
    (he : Evolves Q (insertPotential V u) u) (hv : Within Q v) (hs : 0 < s) (x) :
    (1 - ∫ r in 0..s, k c r) * v s x ≤ u s x := by
  rcases le_total 0 (1 - ∫ r in 0..s, k c r) with hp|hp
  · apply (mul_le_mul_of_nonneg_left (hv.le s hs x) hp).trans
    have hh := (abs_le.mp (H.relative_error hu he hs x)).1
    linarith
  exact (mul_nonpos_of_nonpos_of_nonneg hp (hv.nn _ hs x)).trans (hu.nn s hs x)

lemma zero_budget (hb : Rate b) :
    Tendsto (fun s => ∫ r in 0..s, b r) (𝓝[>] 0) (𝓝 0) := by
  have hh := (hb.int 1 one_pos).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have he := hh.continuousOn 0 left_mem_uIcc
  have hr : 𝓝[>] (0:ℝ) ≤ 𝓝[uIcc (0:ℝ) 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
        (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self)))
  simpa using! he.tendsto.mono_left hr

end StableHeat.Mix

#print axioms StableHeat.Mix.Linear.Clip.rate_on
#print axioms StableHeat.Mix.Linear.Clip.relative_error
#print axioms StableHeat.Mix.Linear.Clip.scale_start
#print axioms StableHeat.Mix.zero_budget

