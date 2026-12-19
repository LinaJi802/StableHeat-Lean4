import StableHeat.Launch.Gate

/-! Uniform mass in every fixed far tail for small initial differences. The lower bound is independent of the size of the prescribed increase. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


universe w₀

def Surge (a R C ε b : ℝ) : Prop :=
  ∀ {Ω : Type w₀} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
    {S h ξ z : ℝ} {I : Ω → ℝ} {H : Twin N μ η X Y u v},
    Launch H R S h ξ z I → 0 < h → z ∈ Ioc (0:ℝ) b →
      ε*z*h^p a ≤ win P I X Y (S+h) (target a C z h)

lemma tail_arithmetic (hl : 0 < L) (hz : 0 < z) (hh : 0 < h)
    (h₁ : 160*exp (-4*n) ≤ w)
    (h₂ : w*z ≤ (2*first z n+L*h^(-p a)*(2*x))*40) :
    w/(160*L)*z*h^p a ≤ x := by
  have hv := rpow_pos_of_pos hh (p a)
  unfold first at h₂
  rw [rpow_neg hh.le] at h₂
  have hu : w*z ≤ 160*L*(h^p a)⁻¹*x := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hz.le]
  field_simp at hu ⊢
  linarith only [hu]

theorem surge (ha : a ∈ Ioo (1:ℝ) 2) (hl : 19/10 ≤ a) (hr : 0 < R) :
    ∃ ε > 0, ∀ C > 0, ∃ b > 0, Surge.{w₀} a R C ε b := by
  obtain ⟨D,hd⟩ := roof ha
  obtain ⟨L,hL,hℓ⟩ := Both.F_upper ha
  have he := savingSeed_pos ha hr D
  refine ⟨savingSeed a R D/(160*L),by positivity,fun C hc => ?_⟩
  have hu := ((vanishes (by norm_num : (-4:ℝ) < 0)).const_mul 160)
  rw [mul_zero] at hu
  obtain ⟨n,⟨ht,hp⟩,hn⟩ := (((tuning ha hr hd).and (pilots ha hl hc)).and
    (hu.eventually (gt_mem_nhds he))).exists
  refine ⟨exp (-4*n),exp_pos _,?_⟩
  intro Ω m P hP ℱ N μ η X Y u v S h ξ z I H J hh hz
  exact tail_arithmetic hL hz.1 hh (le_of_lt hn) (J.tail ⟨hp,hz.1,hh,hz.2⟩ ht ⟨hL,hℓ⟩)

end StableHeat.Growth
