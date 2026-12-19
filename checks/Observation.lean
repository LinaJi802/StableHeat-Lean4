import checks.DensityClock
import checks.ContactProbability
import checks.StartingTail

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The actual tests, likelihood and logarithmic jump rates of (4.5)–(4.10).
The sole arbitrary coordinate of a record beyond the ordered pair and
the sample is the candidate path Z of the log-likelihood. -/

variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}

def testGap (X Y : Path Ω) (a h : ℝ) (b : (ℝ × ℝ) × Ω) (τ : ℝ) :=
  let s := age h b.1.1 τ
  difference (X s b.2) (Y s b.2) (cone a (b.1.1+h) b.1.2 s)

def record (X Y : Path Ω) (u u' : Density Ω) (a z h : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) (b : (ℝ × ℝ) × Ω) : LogSample where
  T := spanTime h b.1.1
  E := massClock h b.1.1 (exp (√(ell h))*z) (fun s => capital X Y s b.2)
  R := Z b
  G := fun τ => Laplace.G X Y a z h b.1.1 b.1.2 (age h b.1.1 τ) b.2
  P := fun τ =>
    let s := age h b.1.1 τ
    rates a (testGap X Y a h b τ) (b.1.1+h-s) b.1.2 (u s b.2) (u' s b.2)

local notation "S₀" => record X Y u u' a z h Z b₀

structure Live (X Y : Path Ω) (u u' : Density Ω)
    (a z h : ℝ) (b : (ℝ × ℝ) × Ω) : Prop where
  inRect : b.1 ∈ Laplace.rect
  onPath : OnPath X Y u u' b.2
  separated : ∃ δ > 0, ∀ s ∈ Icc 0 b.1.1,
    δ ≤ Laplace.G X Y a z h b.1.1 b.1.2 s b.2 ∧
    z * Laplace.G X Y a z h b.1.1 b.1.2 s b.2 ≤
      difference (X s b.2) (Y s b.2) (cone a (b.1.1+h) b.1.2 s)

namespace Live
variable (H : Live X Y u u' a z h b₀)
include H

lemma bounds (hw : Wide a h) :
    (S₀).T ∈ Icc (ell h-1) (ell h+1) ∧ (S₀).E ∈ Icc 0 (S₀).T :=
  ⟨hw.span H.inRect.1,clock_range hw.step.1 (le_trans (by norm_num) H.inRect.1.1)⟩

lemma separated_test (hw : Wide a h) (hz : 0 < z) :
    ∃ δ > 0, ∀ t ∈ Icc 0 (S₀).T, δ ≤ testGap X Y a h b₀ t ∧ 0 < (S₀).G t := by
  obtain ⟨δ,hδ,hu⟩ := H.separated
  exact ⟨z*δ,mul_pos hz hδ,fun t ht => by
    obtain ⟨hp,hq⟩ := hu _ (hw.actual H.inRect.1 ht).1
    exact ⟨(mul_le_mul_of_nonneg_left hp hz.le).trans hq,hδ.trans_le hp⟩⟩

lemma below (hw : Wide a h) (ht : t ∈ Ico (0:ℝ) (S₀).E) :
    let s := age h b₀.1.1 t
    (Y s b₀.2 : Measure ℝ) ≤ (X s b₀.2 : Measure ℝ) ∧
      capital X Y s b₀.2 ≤ exp (√(ell h))*z := by
  have hs := (hw.actual H.inRect.1
    ⟨ht.1,ht.2.le.trans (H.bounds (Z := Z) hw).2.2⟩).1
  exact ⟨H.onPath.1 _ (Icc_subset_Icc_right H.inRect.1.2 hs),
    hw.under H.inRect.1 ht⟩

theorem ceiling (hw : Wide a h) (hz : 0 < z) :
    ∀ t ∈ Ico (ell h/2) (S₀).E, log ((S₀).G t) < 21/10*t := by
  intro t ht
  obtain ⟨_,_,hp⟩ := H.separated_test (Z := Z) hw hz
  have ht' : t ∈ Ico (0:ℝ) (S₀).E := ⟨by linarith [ht.1,hw.lower],ht.2⟩
  have hl := ht.2.le.trans (H.bounds (Z := Z) hw).2.2
  have hb := H.below (Z := Z) hw ht'
  exact hw.ceiling H.inRect.1 hz hb.1 hb.2 ⟨ht.1,hl⟩ (hp _ ⟨ht'.1,hl⟩).2

theorem small (hw : Wide a h) (hs : scale a h ≤ h)
    (hz : z ≤ exp (-(nSteps h:ℝ))) (ht : t ∈ Ico (0:ℝ) (S₀).E) :
    testGap X Y a h b₀ t ≤ h := by
  have ht' := (hw.actual H.inRect.1
    ⟨ht.1,ht.2.le.trans (H.bounds (Z := Z) hw).2.2⟩).1.2
  have hd := H.below (Z := Z) hw ht
  have hr : h ≤ b₀.1.1+h-age h b₀.1.1 t := by linarith only [ht']
  have hj := gap_small hw.alpha hw.step.1 hr hd.1 hd.2 hz b₀.1.2
  have hn := mul_nonneg (rpow_nonneg (hw.step.1.le.trans hr) (-p a))
    (sub_nonneg.mpr (mass_le hd.1))
  exact (le_add_of_nonneg_right hn).trans (hj.trans hs)

end Live

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.bounds
#print axioms StableHeat.Growth.Sampling.Live.separated_test
#print axioms StableHeat.Growth.Sampling.Live.ceiling
#print axioms StableHeat.Growth.Sampling.Live.small

