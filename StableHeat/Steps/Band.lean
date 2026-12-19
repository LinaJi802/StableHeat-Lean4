import StableHeat.Steps.Slice

/-! Conditional mean at least four on the screened starting band. -/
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


lemma Twin.big_step (H : Twin N μ η X Y u u') (G₀ : Strategy.{w₀} a L δ b d)
    (hs : 0 ≤ S) (hh : 0 < h) (ht : S+h ≤ 1) (hz : z ∈ Ioc (0:ℝ) d)
    (hA : MeasurableSet[ℱ S] A) (ha : A ⊆ band X Y a L δ S h ξ z) (hp : 0 < P.real A) :
    4*(∫ ω in A, capital X Y S ω ∂P) ≤
      ∫ ω in A, capital X Y (S+h) ω*gainStep X Y b S (S+h) ω ∂P := by
  have hb := G₀.hb
  have hn := hz.1
  have hm := ℱ.le _ _ hA
  have he := G₀.pay H hs hh ht hz hA ha hp
  have ht' : S+h ∈ Icc (0:ℝ) 1 := ⟨by positivity,ht⟩
  let C := target a (2*exp b) z h
  let U ω := upperPart C (capital X Y (S+h) ω)
  have hi : Integrable U P := by
    simpa only [Pi.one_apply,one_mul] using
      (H.win_budget (Stake.oneStake P ℱ S) ht' (C := C) (by unfold C target; positivity)).int
  have hu : (∫ ω in A, capital X Y S ω ∂P) ≤ ∫ _ in A, 2*z*h^p a ∂P :=
    setIntegral_mono_on (H.cap_int ⟨hs,(le_add_of_nonneg_right hh.le).trans ht⟩).integrableOn (integrable_const _) hm
      (fun ω hw => (ha hw).1.2)
  rw [setIntegral_const,smul_eq_mul] at hu
  have hj := (H.cap_int ⟨hs,(le_add_of_nonneg_right hh.le).trans ht⟩).integrableOn (s := A)
  have hk := hi.integrableOn (s := A)
  refine le_trans (b := ∫ ω in A, b*U ω - capital X Y S ω ∂P) ?_ ?_
  · rw [integral_sub (hk.const_mul _) hj,integral_const_mul]
    unfold U C
    linarith only [hu,he]
  · refine integral_mono_ae ((hk.const_mul b).sub' hj)
      (H.step_int hs (le_add_of_nonneg_right hh.le) ht hb.le).integrableOn ?_
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (H.capital_nn ht')] with ω hw ho
    obtain ⟨h₁,h₂⟩ := (ha hw).1
    have hp' : 0 < capital X Y S ω := lt_of_lt_of_le (by positivity) h₁
    have h₃ : exp b * capital X Y S ω ≤ C := by
      unfold C target
      linarith only [mul_le_mul_of_nonneg_left h₂ (exp_pos b).le]
    refine le_trans ?_ (cap_bound hb.le hp' ho)
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (upperPart_anti h₃ ho) hb.le) _

lemma dyadic_cover (_hd : 0 < d) (hx : x ∈ Ioc (0:ℝ) d) :
    ∃ n : ℕ, x ∈ Icc (d*grid (n+1)) (2*(d*grid (n+1))) := by
  have hl := Mix.grid_lim.const_mul d
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hx.1)).exists
  have h (k : ℕ) (hk : d * grid k < x) :
      ∃ n : ℕ, x ∈ Icc (d*grid (n+1)) (2*(d*grid (n+1))) := by
    induction k with
    | zero => rw [grid_zero,mul_one] at hk; exact (hx.2.not_gt hk).elim
    | succ k ih =>
      rcases lt_or_ge (d*grid k) x with e|e
      · exact ih e
      · exact ⟨k,hk.le,by rw [grid_succ]; linarith⟩
  exact h n hn

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma mean_rise (G₀ : Strategy.{w₀} a L δ b d) (hs : 0 ≤ S) (hh : 0 < h) (ht : S+h ≤ 1) (ξ) :
    ∀ᵐ ω ∂Q₀, Mₜ S ω ≤ d*h^p a → 1/2 ≤ bg Y a L S h ξ ω → 1/2 ≤ geo X Y δ S h ξ ω →
      4 ≤ stepMean Q₀ ℱ X Y b S (S+h) ω := by
  have hh' := rpow_pos_of_pos hh (p a)
  have hb := G₀.small
  have he : ∀ᵐ ω ∂Q₀, ∀ n, ω ∈ band X Y a L δ S h ξ (d*grid (n+1)) →
      4 ≤ stepMean Q₀ ℱ X Y b S (S+h) ω := by
    refine ae_all_iff.mpr fun n => q₀.mean_on hs (le_add_of_nonneg_right hh.le) ht G₀.hb.le
      (G₀.band_meas H hs hh _ _) (fun E hE he hp => H.big_step G₀ hs hh ht ?_ hE he hp)
    exact ⟨mul_pos hb (grid_pos _),mul_le_of_le_one_right hb.le (grid_le _)⟩
  filter_upwards [he,q₀.pos ⟨hs,by linarith⟩] with ω hω hn h₁ h₂ h₃
  obtain ⟨n,h₄,h₅⟩ := dyadic_cover hb
    (show Mₜ S ω/h^p a ∈ Ioc (0:ℝ) d from ⟨div_pos hn hh',(div_le_iff₀ hh').mpr h₁⟩)
  exact hω n ⟨⟨(le_div_iff₀ hh').mp h₄,(div_le_iff₀ hh').mp h₅⟩,h₂,h₃⟩

end Share
end StableHeat.Growth
