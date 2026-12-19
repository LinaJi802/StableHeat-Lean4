import checks.StoppedRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Only endpoint martingale increments are needed for (4.9). This avoids
a maximal inequality: test each boundary at the first contact itself. -/

structure LogSample where
  T : ℝ
  E : ℝ
  P : ℝ → LogRates
  R : ℝ → ℝ
  G : ℝ → ℝ

namespace LogSample
variable (S : LogSample)

def cost (t : ℝ) := (S.P t).cost
def stop (l : ℝ) := omega l S.E S.cost S.R
def total (l : ℝ) := acc l (S.stop l) S.cost
def vr (l : ℝ) := acc l (S.stop l) (fun s => (S.P s).likeVar)
def vg (l : ℝ) := acc l (S.stop l) (fun s => (S.P s).gapVar)
def mr (l : ℝ) :=
  S.R (S.stop l) - acc l (S.stop l) (fun s => (S.P s).like)
def mg (l : ℝ) :=
  log (S.G (max (l/2) (S.stop l))) - log (S.G (l/2)) -
    acc l (S.stop l) (fun s => (S.P s).gap)

structure Good (l C : ℝ) : Prop where
  large : 1 ≤ l
  positive : 0 ≤ C
  domain : S.T ∈ Icc (l-1) (l+1)
  exit : S.E ≤ S.T
  law : LogPath l S.E S.cost S.R
  drift : RatesOn l (S.stop l) C S.P
  ceiling : ∀ t ∈ Ico (l/2) S.E, log (S.G t) < 21/10*t

namespace Good
variable {S} (H : S.Good l C)
include H

lemma horizon : S.stop l ∈ Icc (0:ℝ) S.T :=
  ⟨H.law.gstops.1.1,H.law.gstops.1.2.trans H.exit⟩

lemma exp_le : exp (S.R (S.stop l)) ≤ exp (S.stop l/4) :=
  (H.law.gstops.2.2.1 _ ⟨H.horizon.1,le_rfl⟩).2

lemma budget : S.total l ≤ 9*S.stop l :=
  (H.law.gstops.2.2.1 _ ⟨H.horizon.1,le_rfl⟩).1

theorem estimates :
    S.total l ≤ 9*S.T ∧
    S.R (S.stop l) - S.mr l ≤ S.stop l/16 ∧
    log (S.G (l/2)) + S.mg l - S.stop l + 7/18*S.total l ≤
      log (S.G (max (l/2) (S.stop l))) ∧
    S.vr l ≤ l ∧ S.vg l ≤ 20*C*l := by
  have h₀ := H.horizon
  have h₁ := H.domain.2
  have h₂ := H.large
  have hi := H.law.regular.mono_set
    (Ioc_subset_Ioc_right (show S.stop l ≤ S.E from H.law.gstops.1.2))
  obtain ⟨h₃,h₄,h₅,h₆⟩ := H.drift.total H.positive (zero_le_one.trans h₂) h₀.1 hi H.budget
  refine ⟨H.budget.trans (mul_le_mul_of_nonneg_left h₀.2 (by norm_num)),?_,?_,?_,?_⟩
  · simpa only [mr,sub_sub_cancel] using h₃
  · unfold mg total cost
    linarith only [h₄]
  · unfold vr
    linarith only [h₁,h₂,h₀.2,h₅]
  exact h₆.trans ((mul_le_mul_of_nonneg_left
    (by linarith only [h₀.2,h₁,h₂] : 10*S.stop l ≤ 20*l) H.positive).trans_eq (by ring))

theorem early (he : S.stop l < S.T) :
    S.E < S.T ∨ log (S.G (l/2)) < -l/10 ∨
      3*l/32 ≤ S.mr l ∨ S.mg l < -l/10 := by
  by_contra! hn
  obtain ⟨ht,hdis⟩ := H.law.gstops.2.2.2 (he.trans_le hn.1)
  change l/2 < S.stop l at ht
  rcases hdis with hcost|hlike
  · change S.total l = 9*S.stop l at hcost
    have hg := H.estimates.2.2.1
    rw [max_eq_right ht.le] at hg
    have hv := H.ceiling _ ⟨ht.le,he.trans_le hn.1⟩
    linarith only [hv,hg,hn.2.1,hn.2.2.2,ht,hcost]
  change S.R (S.stop l) = S.stop l/4 at hlike
  linarith only [H.estimates.2.1,hlike,ht,hn.2.2.1]

end Good
end LogSample

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LogSample.Good.estimates
#print axioms StableHeat.Growth.Sampling.LogSample.Good.early

