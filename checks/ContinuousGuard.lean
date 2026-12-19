import checks.RestrictedRate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {w₀ : Ω} {δ : ℝ}

lemma guard_closed (hc : Cutoff ℱ T (guardCut T δ X))
    (hX : ContinuousOn (fun s => X s w₀) (Icc 0 T)) (h0 : δ ≤ X 0 w₀) :
    δ ≤ X (guardCut T δ X w₀) w₀ := by
  let r := guardCut T δ X w₀
  have hr : r ∈ Icc 0 T := hc.range _
  rcases hr.1.eq_or_lt with he|he
  · change δ ≤ X r w₀
    rw [← he]
    exact h0
  apply ge_of_tendsto ((hX r hr).tendsto.mono_left (past_filter ⟨he,hr.2⟩))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds he),self_mem_nhdsWithin] with t ht hv
  have hu : t < T := lt_of_lt_of_le hv hr.2
  exact guard_lower ht hv ((hX t ⟨ht,hu.le⟩).tendsto.mono_left
    (nhdsWithin_mono _ (Icc_subset_Icc_left ht))) hu

omit m in
lemma guard_full (ht : 0 ≤ T) (hx : ∀ t ∈ Icc 0 T, δ ≤ X t w₀) :
    guardCut T δ X w₀ = T := by
  have hn : T ∈ guardSet T δ X w₀ := Or.inl rfl
  refine le_antisymm (csInf_le ⟨0,guard_bdd ht _ _ _⟩ hn)
    (le_csInf (Set.nonempty_of_mem hn) ?_)
  rintro r (rfl|⟨q,rfl,hr,hh⟩)
  · exact le_rfl
  exact ((hx _ hr).not_gt hh).elim

/-- Stop as soon as the total absolute drift passes n. -/
def variationStop (T : ℝ) (R : Ω × ℝ → ℝ) (n : ℕ) :=
  guardCut T (-(n:ℝ)) (fun t w => -built (fun q => |R q|) t w)

lemma variation_cut [ℱ.IsRightContinuous] (hT : 0 ≤ T)
    (hm : Measurable[pred ℱ] (fun q : ℝ × Ω => R (q.2,q.1))) (n) :
    Cutoff ℱ T (variationStop T R n) := by
  let _ := pred ℱ
  exact guard_stop hT _ fun r _ => ((earlier_built (R := fun q => |R q|)
    ((show Continuous (fun x : ℝ => |x|) from continuous_id.abs).measurable.comp hm)).read r).neg

lemma variation_end [SFinite Q] (hT : 0 ≤ T) (hi : Integrable R (clock Q 0 T)) :
    ∀ᵐ w ∂Q, ∀ᶠ n in atTop, variationStop T R n w = T := by
  filter_upwards [built_continuous hT hi.abs] with w hw
  obtain ⟨c,hc⟩ := isCompact_Icc.bddAbove_image hw
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
  apply guard_full hT
  intro t ht
  exact neg_le_neg ((hc (mem_image_of_mem _ ht)).trans hn)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.guard_closed
#print axioms StableHeat.Growth.Sampling.Quadratic.guard_full
#print axioms StableHeat.Growth.Sampling.Quadratic.variation_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.variation_end

