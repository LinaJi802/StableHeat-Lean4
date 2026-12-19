import StableHeat.Picard.Good

/-! The random measure integral at a good sample is a finite sum whenever its integrand vanishes on inactive marks. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

def Good.points (h : Good a d μ ω) (T : ℝ) := (h.active_finite T).toFinset

variable (h : Good a d μ ω)
lemma Good.mem : p ∈ h.points T ↔ p ∈ live a d T μ ω ∧ N ω {p} = 1 :=
  (h.active_finite T).mem_toFinset

lemma Good.has_atom (hp : p ∈ h.points T) : N ω {p} ≠ 0 := by
  rw [(h.mem.mp hp).2]; norm_num

lemma Good.supported (hp : p ∈ h.points T) : p.1 ∈ Ioc 0 T := (h.mem.mp hp).1.1

lemma Good.lsum {F : Mark → ℝ≥0∞}
    (he : ∀ p, F p ≠ 0 → p ∈ live a d T μ ω) :
    (∫⁻ p, F p ∂N ω) = ∑ p ∈ h.points T, F p := by
  have hi : F =ᵐ[N ω] (↑(h.points T) : Set Mark).indicator F := by
    filter_upwards [h.marks] with p hp
    by_cases hb : F p = 0
    · simp [indicator_apply,hb]
    exact (indicator_of_mem (show p ∈ (↑(h.points T) : Set Mark) from
      h.mem.mpr ⟨he _ hb,hp.2.1.1⟩) F).symm
  rw [lintegral_congr_ae hi,lintegral_indicator (h.points T).measurableSet,lintegral_finset]
  exact Finset.sum_congr rfl fun p hp => by rw [(h.mem.mp hp).2,mul_one]

lemma Good.propagated (ha : 0 < a) (ht : t ≤ T) (x) :
    limit a d μ ω t x = seed a d μ t x +
      ∑ p ∈ h.points T, carry a d t x p * bill a d μ ω p := by
  refine (congrFun (congrFun (congrFun (fixed ha d μ) ω) t) x).symm.trans ?_
  refine congrArg (_ + ·) (h.lsum fun p hp => ?_)
  change carry a d t x p * bill a d μ ω p ≠ 0 at hp
  obtain ⟨hp₁,hp₂⟩ := mul_ne_zero_iff.mp hp
  by_cases hs : 0 < p.1 ∧ p.1 < t
  · exact ⟨⟨hs.1,hs.2.le.trans ht⟩,pos_iff_ne_zero.mpr hp₂⟩
  exact (hp₁ (ite_eq_right hs)).elim

include h in
lemma Good.finite_limit (ha : 0 < a) (hd : 0 ≤ d) (t x) : limit a d μ ω t x ≠ ∞ := by
  rw [h.propagated ha (le_refl t)]
  apply ENNReal.add_ne_top.mpr
  constructor
  · unfold seed survival heat
    split <;> finiteness
  · apply ENNReal.sum_ne_top.mpr
    intro p hp
    rw [h.bill_eq ha hd (h.has_atom hp)]
    unfold carry survival
    split <;> finiteness

end StableHeat.Cut
