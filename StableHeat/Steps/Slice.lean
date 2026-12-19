import StableHeat.Steps.Mean

/-! Using the uniform tail bound on a dyadic band of starting masses. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
universe w₀
variable {Ω : Type w₀} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


lemma upperPart_anti (h : x ≤ y) (hz : 0 ≤ z) : upperPart y z ≤ upperPart x z := by
  unfold upperPart
  split_ifs <;> linarith

omit [IsProbabilityMeasure P] in
lemma win_event (X Y : Path Ω) (t C) (hA : MeasurableSet A) :
    win P (A.indicator fun _ => (P.real A)⁻¹) X Y t C =
      (P.real A)⁻¹ * ∫ ω in A, upperPart C (capital X Y t ω) ∂P := by
  rw [win,← integral_const_mul,← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h])

structure Strategy (a L δ b d : ℝ) : Prop where
  hL : 0 < L
  hd : 0 < δ
  hb : 0 < b
  small : 0 < d
  offer : ∃ R > 0, 1/L ≤ R ∧ 4*exp (12/δ) ≤ R ∧
    ∃ ε > 0, b*ε = 10 ∧ Surge.{w₀} a R (2*exp b) ε d

lemma strategy (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hL : 0 < L) (hd : 0 < δ) :
    ∃ b d, Strategy.{w₀} a L δ b d := by
  have hl : 19/10 ≤ a := by
    rw [p,div_lt_iff₀ (sub_pos.mpr ha.1)] at hp
    linarith
  let R := max (1/L) (4*exp (12/δ))
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨ε,he,h⟩ := surge.{w₀} ha hl hr
  obtain ⟨d,hd',hv⟩ := h (2*exp (10/ε)) (by positivity)
  exact ⟨10/ε,d,hL,hd,by positivity,hd',R,hr,le_max_left _ _,le_max_right _ _,
    ε,he,div_mul_cancel₀ _ he.ne',hv⟩

def band (X Y : Path Ω) (a L δ S h ξ z : ℝ) := {ω |
    capital X Y S ω ∈ Icc (z*h^p a) (2*z*h^p a) ∧
    1/2 ≤ bg Y a L S h ξ ω ∧ 1/2 ≤ geo X Y δ S h ξ ω}

namespace Strategy
variable (G₀ : Strategy.{w₀} a L δ b d)
include G₀

omit [IsProbabilityMeasure P] in
lemma band_meas (H : Twin N μ η X Y u u') (hs : 0 ≤ S) (hh : 0 < h) (ξ z) :
    MeasurableSet[ℱ S] (band X Y a L δ S h ξ z) := by
  have hm := H.cap_read hs
  have hn := eval_meas (broad_data G₀.hd h ξ).toBB
  exact (measurableSet_Icc.preimage hm).inter
    ((measurableSet_le measurable_const (H.obs hs (screenTest_data a G₀.hL hh ξ).toBB)).inter
      (measurableSet_le measurable_const (((hn.comp (H.high.adapted S hs)).sub
        (hn.comp (H.low.adapted S hs))).div hm)))

lemma pay (H : Twin N μ η X Y u u') (hs : 0 ≤ S) (hh : 0 < h)
    (ht : S+h ≤ 1) (hz : z ∈ Ioc (0:ℝ) d) (hA : MeasurableSet[ℱ S] A)
    (ha : A ⊆ band X Y a L δ S h ξ z) (hp : 0 < P.real A) :
    10*z*h^p a*P.real A ≤ b*(∫ ω in A,
      upperPart (target a (2*exp b) z h) (capital X Y (S+h) ω) ∂P) := by
  obtain ⟨R,hr,h₁,h₂,ε,he,hb,hv⟩ := G₀.offer
  have hn := hz.1
  let I := A.indicator (fun _ => (P.real A)⁻¹)
  have hl : Launch H R S h ξ z I := by
    refine ⟨hr,hs,ht,Stake.event hA hp,?_⟩
    filter_upwards [H.order] with ω hω hk
    have hw : ω ∈ A := by by_contra hg; simp [I,hg] at hk
    obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := ha hw
    have ho := hω S ⟨hs,by linarith⟩
    have h₇ : 0 < capital X Y S ω := lt_of_lt_of_le (by positivity) h₃
    exact ⟨h₄,(div_le_div_of_nonneg_right h₃ hr.le).trans (from_broad G₀.hd h₂ ho h₇ h₆),
      from_screen G₀.hL hh h₁ h₅⟩
  have ht' := hv hl hh hz
  unfold I at ht'
  rw [win_event X Y _ _ (ℱ.le _ _ hA),le_inv_mul_iff₀ hp] at ht'
  rw [← hb]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left ht' G₀.hb.le)

end Strategy
end StableHeat.Growth
