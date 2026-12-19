import StableHeat.Probe.Band

/-! Convert the predictable estimate back to the endpoint law at one deterministic time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def backTest (a n T x t : ℝ) : SpaceTime :=
  fun s => functionV a (terminal a n (T-t) x) (t-s)
def expense (a n : ℝ) := saving n*(4+2*tax a*exp 1*n)
lemma expense_pos (ha : a ∈ Ioo (1:ℝ) 2) (hn : 0 < n) : 0 < expense a n := by
  have ht := tax_pos ha
  exact mul_pos (saving_pos _) (by positivity)

lemma back_end (a n T x t) : backTest a n T x t t = terminal a n (T-t) x := by
  rw [backTest,functionV_nonpos (sub_nonpos.mpr le_rfl)]

omit m in
lemma inspect_end (ha : a ∈ Ioo (1:ℝ) 2) (ht : t < T) (ω : Ω)
    (hu : Represents (X t ω) (u t ω)) (hv : Represents (Y t ω) (u' t ω)) :
    inspect (holding B δ b (cone a T x) (cone a T x) u u') a n T x u' (ω,t) =
      asset B δ b (cone a T x) (backTest a n T x t) X Y t ω := by
  have hp := sub_pos.mpr ht
  have he : pair (u' t ω) (terminal a n (T-t) x) =
      pair (u' t ω) (infiniteTest a (T-t) x) + demand a n (T-t)*pair (u' t ω) (cloud (T-t) x) := by
    have hi := hv.slice.integral (infinite_data ha hp x).toBB
    have hj := hv.slice.integral (observation_data a n hp x).toBB
    simp only [pair,terminal,mul_add]
    rw [integral_add hi hj,← integral_const_mul]
    simp only [observation,mul_left_comm (demand a n (T-t))]
  simp only [inspect,holding,current,tilt,asset,payout,score,back_end,difference,spread,hu.eval,hv.eval,
    he,neg_add,exp_add,cone]
  ring

lemma Twin.sample (H : Twin N μ η X Y u u') (hl : 0 ≤ l) (hh : 0 < h)
    (hv : l = T-2*late h n) (ht : t = T-late h n) (h₁ : t ≤ 1) (hn : 0 < n) (hd : 0 < D)
    (hb : Budget (clock P l t) (inspect (holding B δ b (cone a T x) (cone a T x) u u')
      a n T x u') (late h n*(expense a n*D))) :
    ∃ v ∈ Ioc l t, expected P B δ b (cone a T x) (backTest a n T x v) X Y v ≤
      2*expense a n*D := by
  have hp := late_pos hh n
  have he := expense_pos H.ha hn
  have hu := ((ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := t))).and
    (swapped_ae ((H.high.shrink h₁).slices hl))).and (swapped_ae ((H.low.shrink h₁).slices hl))
  obtain ⟨v,⟨⟨hr,h₁⟩,h₂⟩,h₃⟩ := Budget.choose (μ := P) (σ := volume.restrict (Ioc l t))
    hb hu (D := 2*expense a n*D) (by
      rw [measureReal_restrict_apply_univ,volume_real_Ioc,show t-l = late h n by linarith,
        max_eq_left hp.le]
      linarith only [mul_pos hp (mul_pos he hd)])
  exact ⟨v,hr,(h₃.transfer (g := asset B δ b (cone a T x) (backTest a n T x v) X Y v)
    ((h₁.and h₂).mono fun ω hw =>
      inspect_end H.ha (by linarith [hr.2]) ω hw.1 hw.2)).le⟩

end StableHeat.Growth
