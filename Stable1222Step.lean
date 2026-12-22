import RevisedConsistency
import checks.SameDataUpper
import checks.VanishingReplacements

/-!
# stable_1222.tex, Proposition 3.1, Step 3 (lines 1792–1808)

The first replacement compares two integrals of the same density against
the same compensated noise. The initial measures may converge weakly, and
the probability spaces may vary. The second replacement uses the previous
time cell. The bounds below concern these stochastic errors, separately
from the subsequent vector Skorokhod convergence argument.
-/

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped NNReal ENNReal
universe u

namespace Replacement
open StableHeat

/-- The constant test for total mass is included separately. -/
def StepTest (φ : ℝ → ℝ) : Prop :=
  (∃ ψ : SchwartzMap ℝ ℝ, φ = ⇑ψ) ∨ φ = fun _ => 1

theorem step3_test {φ : ℝ → ℝ} (hφ : StepTest φ) :
    Measurable φ ∧ ∀ y, |φ y| ≤ size φ := by
  have hf : Heat.BB φ := by
    rcases hφ with ⟨ψ,rfl⟩ | rfl
    · exact (Revision.schwartz_smooth ψ).bb
    · exact ⟨measurable_const,1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩
  obtain ⟨B,hB⟩ := hf.bound
  refine ⟨hf.meas,fun y => ?_⟩
  unfold size
  apply le_csSup _ (mem_range_self y)
  exact ⟨B,forall_mem_range.mpr hB⟩

/-- Exact value of the mark integral in the displayed bound at line 1802. -/
theorem step3_mark {a d w : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hw : 0 ≤ w) :
    (∫ z, min (z * w^(1/a)) d ^ 2 ∂levy a) = C a * w * d^(2-a) := by
  obtain ⟨h₁,h₂⟩ := identity a ha d hd w hw
  refine Eq.trans ?_ (h₁.trans h₂)
  apply integral_congr_ae
  filter_upwards with z
  rw [sq_abs,mul_comm z]
  exact congrArg (fun r : ℝ => r^2) (Cut.J_error a w d z).symm

section
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
  {a d T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {φ : ℝ → ℝ}

/-- Both integral versions exist for every test used in Step 3. -/
theorem step3_pair (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hT : 0 ≤ T)
    (hn : IsNoise a P 𝓕 N) (hx : Cutoff.Equation a d P 𝓕 N μ X v)
    (hφ : StepTest φ) :
    ∃ I J, Pair a d T P 𝓕 N v φ I J := by
  let R := bundle hn
  obtain ⟨hp,hw⟩ := real_equation R hx
  obtain ⟨F,hu,hb⟩ := hw.reading hp ha hd hT
  obtain ⟨hm,hB⟩ := step3_test hφ
  obtain ⟨⟨J,hj⟩,hcut⟩ := Mesh.two_processes R.extend.toNoise ha hT hm hB hu hb
  obtain ⟨I,hi⟩ := hcut d hd.le
  exact ⟨I,J,(any_pair_iff R).mpr ⟨hi,hj⟩⟩

/-- Doob's inequality gives the factor four after the isometry.
The bound is independent of the chosen càdlàg versions. -/
theorem step3_first (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hT : 0 ≤ T)
    (hn : IsNoise a P 𝓕 N) (hx : Cutoff.Equation a d P 𝓕 N μ X v)
    (hφ : StepTest φ) {I J : Process Ω} (hpair : Pair a d T P 𝓕 N v φ I J) :
    Integrable (maximum T I J) P ∧
      (∫ w, maximum T I J w ∂P) ≤ 4 * printed a d T μ φ := by
  let R := bundle hn
  obtain ⟨hp,hw⟩ := real_equation R hx
  obtain ⟨F,hu,hb⟩ := hw.reading hp ha hd hT
  obtain ⟨hm,hB⟩ := step3_test hφ
  obtain ⟨hi,hj⟩ := (any_pair_iff R).mp hpair
  have hh := Mesh.first_replacement ha hd hT hm hB hu hb hi hj
  refine ⟨hh.int,hh.le.trans_eq ?_⟩
  change 4 * C a * size φ ^ 2 * (T * (μ.mass : ℝ)) * d ^ (2-a) =
    4 * (C a * size φ ^ 2 * T * (μ.mass : ℝ) * d ^ (2-a))
  ring

end

/-- The squared supremum is O(dₙ^(2−a)) with one constant for the entire
sequence, including weakly convergent initial measures (lines 1721–1723). -/
theorem step3_varying {a T : ℝ} {φ : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hφ : StepTest φ) {μ : State} {U : ℕ → State}
    (hU : Tendsto U atTop (𝓝 μ)) {d : ℕ → ℝ}
    (hd : ∀ i, 0 < d i) (hl : Tendsto d atTop (𝓝 0))
    (Ω : ℕ → Type u) [m : ∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (𝓕 : ∀ i, Filtration ℝ≥0 (m i)) (N : ∀ i, Ω i → Measure Mark)
    (X : ∀ i, Path (Ω i)) (v : ∀ i, Density (Ω i)) (I J : ∀ i, Process (Ω i))
    (hn : ∀ i, IsNoise a (P i) (𝓕 i) (N i))
    (he : ∀ i, Cutoff.Equation a (d i) (P i) (𝓕 i) (N i) (U i) (X i) (v i))
    (hp : ∀ i, Pair a (d i) T (P i) (𝓕 i) (N i) (v i) φ (I i) (J i)) :
    let E := fun i => ∫ w, maximum T (I i) (J i) w ∂P i
    (∃ B : ℝ, ∀ i, Integrable (maximum T (I i) (J i)) (P i) ∧
      E i ≤ B * (d i)^(2-a)) ∧ Tendsto E atTop (𝓝 0) := by
  intro E
  obtain ⟨M,hM⟩ := ((SPDE.mass_cont.tendsto _).comp hU).bddAbove_range
  let B := 4 * C a * size φ ^ 2 * T * M
  have hc : 0 < C a := by
    have h₁ : 0 < c a := Levy.c_pos ha
    have h₂ := sub_pos.mpr ha.2
    have h₃ := zero_lt_one.trans ha.1
    unfold C
    positivity
  have hbound (i : ℕ) : Integrable (maximum T (I i) (J i)) (P i) ∧
      E i ≤ B * (d i)^(2-a) := by
    obtain ⟨hi,hb⟩ := step3_first ha (hd i) hT (hn i) (he i) hφ (hp i)
    refine ⟨hi,hb.trans ?_⟩
    have hm : ((U i).mass : ℝ) ≤ M := hM (mem_range_self i)
    unfold printed B
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (rpow_nonneg (hd i).le _)
  refine ⟨⟨B,hbound⟩,?_⟩
  have ht := (hl.rpow_const_nhds_zero (sub_pos.mpr ha.2)).const_mul B
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hbound i).2)

end Replacement

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a T ε : ℝ} {φ : ℝ → ℝ} {F : Ω → Lone T}

/-- The predictable density of the limit can be chosen with delayed
approximations satisfying both the explicit bound and convergence. -/
theorem step3_second (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hφ : Replacement.StepTest φ) (hp : PastField ℱ F)
    (hn : ∀ᵐ w ∂P, Positive (F w)) (hm : Measurable F)
    (he : Integrable (fun w => ‖F w‖) P) :
    ∃ V : SPDE.Density Ω, ∃ I : ℝ → Ω → ℝ, ∃ K : ℕ → ℝ → Ω → ℝ,
      Reading P ℱ V F ∧ IntegralOn N (tested a φ V) T I ∧
      (∀ l, IntegralOn N (tested a φ (historyAverage l F)) T (K l)) ∧
      (∀ l, Budget P (peak (I-K l) T) (errorTwo P a (Replacement.size φ) l F)) ∧
      Tendsto (fun l => ∫ w, peak (I-K l) T w ∂P) atTop (𝓝 0) := by
  obtain ⟨κ,_,hu⟩ := reading_limit hp hn hm he
  obtain ⟨hψ,hb⟩ := Replacement.step3_test hφ
  obtain ⟨I,hi⟩ := (two_processes N ha hT hψ hb hu
    (C := ∫ w, ‖F w‖ ∂P) ⟨ae_of_all _ fun _ => norm_nonneg _,he,le_rfl⟩).1
  choose K hk using delayed_process N ha hT hψ hb hp hm hn he
  exact ⟨_,I,K,hu,hi,hk,fun l => history_error ha hT hψ hb hu hp hm he hi (hk l),
    history_error_limit ha hT hψ hb hu hp hm he hi hk⟩

/-- For the constructed regularizations from a fixed state, the second
error tends to zero uniformly over every positive cutoff. -/
theorem step3_uniform (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : Replacement.StepTest φ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d > 0, ∀ I J,
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T I →
      IntegralOn R.toNoise (tested a φ (historyAverage l (sampleField R μ T d))) T J →
      Budget P (peak (I-J) T) ε := by
  obtain ⟨hψ,hb⟩ := Replacement.step3_test hφ
  exact uniform_history_error R ha μ hT hψ hb hε

end Mesh
end Manuscript

#print axioms Manuscript.Replacement.step3_test
#print axioms Manuscript.Replacement.step3_mark
#print axioms Manuscript.Replacement.step3_pair
#print axioms Manuscript.Replacement.step3_first
#print axioms Manuscript.Replacement.step3_varying
#print axioms Manuscript.Mesh.step3_second
#print axioms Manuscript.Mesh.step3_uniform
