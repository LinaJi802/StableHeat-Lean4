import StableHeat.Launch.Limit

/-! A single finite rate works simultaneously for every centre and time selected by averaging. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


namespace Regime
variable (W₀ : Regime a C n z h)
include W₀

omit [IsProbabilityMeasure P] in
lemma enforce (H : Twin N μ η X Y u u') (hs : 0 ≤ S) (ht : S+h ≤ 1) :
    ∃ d ≥ 0, ∀ T x ξ, Focus S h ξ T x →
      ∀ᵐ w ∂clock P S (endBand T h n), 2*target a C z h < equity u u' w →
        cost a (7/8) (first z n) (cone a T x) u u' w ≤ gate (2*target a C z h) d u u' w ∧
        1 ≤ saving n*late h n*gate (2*target a C z h) d u u' w := by
  have hp := W₀.last_pos
  have hd := first_pos W₀.hz n
  have hm := W₀.goal_pos
  have hu := saving_pos n
  let G := saving n * late h n
  let m := 2*target a C z h
  have hg : 0 < G := mul_pos hu hp
  have hi : 0 < m := mul_pos (by norm_num) hm
  let A := late h n ^ (-p a) * StableHeat.F a 0
  let d := max (ceiling a (first z n) A) (1/(G*m))
  have hy : 1/(G*m) ≤ d := le_max_right _ _
  have hx : 0 ≤ d := le_trans (by positivity) hy
  refine ⟨d,hx,fun T x ξ hf => ?_⟩
  have hh := W₀.latest T
  filter_upwards [H.scene hs (hh.le.trans (hf.upper.trans ht)),clock_time P S (endBand T h n)]
    with w hw hr
  intro he
  have hz := hi.le.trans he.le
  have h₁ := hr.2.trans_lt hh
  have hv (y) : cone a T x w.2 y ≤ A := by
    have hb : late h n ≤ T-w.2 := by have := hr.2; unfold endBand at this; linarith
    exact (pole_max H.ha h₁ x y).trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos hp hb (neg_nonpos.mpr (zero_le_one.trans (one_lt_p H.ha).le)))
        ((spectral.1 a H.ha).positive 0).le)
  rw [gate,upperPart,ite_eq_left he.le]
  refine ⟨(hw.intensity_bd H.ha mode7 hd (infinite_data H.ha (sub_pos.mpr h₁) x) hv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hz),?_⟩
  have h₂ := (div_le_iff₀ (mul_pos hg hi)).mp hy
  change 1 ≤ G * (d * equity u u' w)
  exact h₂.trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.le hx) hg.le))

end Regime

lemma Launch.tail (J : Launch H R S h ξ z I) (W₀ : Regime a C n z h) (ht : Tuning a R D n)
    (he : Envelope a L) :
    savingSeed a R D*z ≤ (2*first z n+L*h^(-p a)*(2*win P I X Y (S+h) (target a C z h)))*40 := by
  by_contra! hu
  obtain ⟨d,hd,hk⟩ := W₀.enforce H J.hs J.endTime
  have hm := W₀.goal_pos
  have k := H.gate_meter J.hs (le_add_of_nonneg_right W₀.hh.le) J.endTime
    (show 0 ≤ 2*target a C z h by positivity) hd
  obtain ⟨T,x,hf,hs⟩ := H.select W₀.hl he W₀.hh (first_pos W₀.hz n) J.hs
    J.endTime J.stake hm.le k hu ξ
  have H₁ : Attempt H R S h ξ z I C n T x D (gate (2*target a C z h) d u u') :=
    ⟨J,W₀,hf,k,hs,hk T x ξ hf⟩
  exact H₁.impossible ht

end StableHeat.Growth
