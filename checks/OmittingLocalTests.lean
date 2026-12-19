import checks.ComparisonOnTimes

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


def testedRate (a ε : ℝ) (g : ℝ → ℝ) := rateAt a (pulse a ε) g
def withTest (a h : ℝ) (g f : ℝ → ℝ) (y : ℝ) := g y + test a h f y

theorem localized_test (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < β) :
    ∃ C > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
      Gaussian β L f → Data g →
      LocalizedChange a h (C*L^(a-1)) (testedRate a ε g)
        (testedRate a ε (withTest a h g f)) := by
  obtain ⟨C,hC,hh⟩ := potential_localization ha hb
  refine ⟨C,hC,?_⟩
  intro ε h L f g he hl hL hf hg
  have hp := he.trans_le hl
  have J : Local a (max 1 (1/β)) L h (test a h f) :=
    local_test hb (le_max_left ..) (le_max_right ..) hf.1 hL hf.2 hp
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  refine ⟨ha,hp,by positivity,H.clip_kernel,(H.plus J.hg).clip_kernel,?_⟩
  intro t ht x
  have hu := hh he hl hL hf hg t ht (x/√t)
  rw [Wg,Wg,mul_div_cancel₀ _ (sqrt_pos_of_pos ht).ne',← mul_sub] at hu
  refine ⟨nonneg_of_mul_nonneg_right hu.1 ht,?_⟩
  rw [scalePrice,← mul_div_assoc,le_div_iff₀ ht,mul_comm _ t]
  exact hu.2

theorem remove_on_times (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < β) :
    ∃ C > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
      Gaussian β L f → Data g → ∀ S : Set ℝ, MeasurableSet S →
      let V := testedRate a ε g
      let w := withTest a h g f
      let W := testedRate a ε w
      let D := fun s t => exp (C * L^(a-1) * ∫ r in Ioc s t ∩ S, scalePrice a h r)
      (∀ s > 0, ∀ t ≥ s, ∀ φ, Data φ →
        ∃ u v : SpaceTime, Killed s t W u ∧ Killed s t (omitOn S V W) v ∧
          u s = φ ∧ v s = φ ∧ ∀ r ∈ Icc s t, ∀ x, 0 ≤ u r x ∧
            v r x ∈ Icc (u r x) (D s r * u r x)) ∧
      (∃ v, FromZero K (omitOn S V W) v ∧ ∀ t > 0, ∀ x,
        v t x ∈ Icc (B a (pulse a ε) w t x) (D 0 t * B a (pulse a ε) w t x)) := by
  obtain ⟨C,hC,hh⟩ := localized_test ha hb
  refine ⟨C,hC,?_⟩
  intro ε h L f g he hl hL hf hg S hs
  have J : Local a (max 1 (1/β)) L h (test a h f) :=
    local_test hb (le_max_left ..) (le_max_right ..) hf.1 hL hf.2 (he.trans_le hl)
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  have hc := hh he hl hL hf hg
  exact ⟨fun _ hp _ ht _ hφ => hc.propagate hs hp ht hφ,
    hc.propagate_from_zero hs (H.plus J.hg).B_initial⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.localized_test
#print axioms StableHeat.Mix.remove_on_times

