import StableHeat.Gap.Polar
import StableHeat.Gap.Dirichlet

/-! Identification of the next eigenvalue, with no discrete-spectrum assumption. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


variable (P : Profile a) (G : Ground P.W l)

lemma centered_estimate (he : Function.Even P.F) (hf : H1 f v)
    (hc : LocalAC f) (hd : ∀ᵐ x, HasDerivAt f (v x) x) :
    p a * normSq f ≤ cost P.W f v + (p a-l)*(dot f G.unit)^2 := by
  have hV := profile_bounded P he
  have hW := P.W_even he
  have hu := G.unit_classical hW
  have he' := green hV G.unit_mem hu
  let c := f 0 / G.unit 0
  have h₀ : minus f c G.unit 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (G.unit_pos 0).ne').symm
  have h₁ := ac_C1 (fun x => (hu x).1) (continuous_const.mul G.D_cont)
  have h₂ : LocalAC (minus f c G.unit) := fun R hR => (hc R hR).sub ((h₁ R hR).const_mul c)
  have h₃ : ∀ᵐ x, HasDerivAt (minus f c G.unit) (minus v c G.dunit x) x := by
    filter_upwards [hd] with x hx
    exact hx.sub ((hu x).1.const_mul c)
  have h := dirichlet P he G.toMode (minus_mem hf.f_mem G.unit_mem.f_mem c)
    (minus_mem hf.v_mem G.unit_mem.v_mem c) h₂ h₀ h₃
  rw [minus_norm hf.f_mem G.unit_mem.f_mem,G.unit_norm,
    minus_cost hV hf G.unit_mem he',G.unit_cost hV hW] at h
  linarith only [h,mul_nonneg (sub_nonneg.mpr (P.lt_p G.toMode).le)
    (sq_nonneg (c-dot f G.unit))]

theorem inequality (he : Function.Even P.F) (hf : H1 f v) :
    p a * normSq f ≤ cost P.W f v + (p a-l)*(dot f G.unit)^2 := by
  obtain ⟨k,hk,hd,heq⟩ := representative (local_of_mem hf.f_mem) (local_of_mem hf.v_mem) hf.weak
  have eg : f =ᵐ[m] k := (ProbabilityTheory.gaussianReal_absolutelyContinuous 0
    (one_ne_zero : (1:NNReal) ≠ 0)).ae_le heq
  have h₁ : normSq f = normSq k := integral_congr_ae (eg.mono fun _ ex => congrArg (·^2) ex)
  have h₂ : cost P.W f v = cost P.W k v := by
    apply integral_congr_ae
    filter_upwards [eg] with x hx
    simp only [integrand,hx]
  have h₃ : dot f G.unit = dot k G.unit :=
    integral_congr_ae (eg.mono fun x ex => congrArg (· * G.unit x) ex)
  rw [h₁,h₂,h₃]
  exact centered_estimate P G he ⟨hf.f_mem.ae_eq eg,hf.v_mem,weak_of_ac hk hd⟩ hk hd

def spectrum (V : ℝ → ℝ) := {b | ∃ g w, H1 g w ∧ 0 < normSq g ∧ Eigen V b g w}

def nextValues (V g : ℝ → ℝ) := {b | ∃ f v, H1 f v ∧ 0 < normSq f ∧
  dot f g = 0 ∧ cost V f v = b * normSq f}

lemma odd_mass (he : Function.Even P.F) : 0 < normSq P.oddG := by
  obtain ⟨x,_,hx⟩ := oddG_nontrivial P
  rw [normSq,gaussian_integral]
  refine mul_pos Z_pos (integral_pos_of_integrable_nonneg_ne_zero (x := x) ?_ ?_ ?_ ?_)
  · exact (continuous_iff_continuousAt.mpr fun t => (weight_deriv t).continuousAt).mul
      ((oddG_cont P).pow 2)
  · exact gaussian_integrable.mp (square_int (odd_mem P he).f_mem)
  · exact fun t => mul_nonneg (weight_pos t).le (sq_nonneg _)
  · exact (mul_pos (weight_pos _) (pow_pos hx _)).ne'

lemma odd_eigen (he : Function.Even P.F) : p a ∈ spectrum P.W :=
  ⟨P.oddG,P.oddV,odd_mem P he,odd_mass P he,green (profile_bounded P he) (odd_mem P he)
    (fun x => ⟨P.doddG x,P.doddV x⟩)⟩

lemma higher (he : Function.Even P.F) (hb : b ∈ spectrum P.W) (hne : b ≠ l) :
    b ∈ nextValues P.W G.unit := by
  obtain ⟨f,v,hf,hp,he'⟩ := hb
  exact ⟨f,v,hf,hp,orthogonal hf G.unit_mem he'
    (green (profile_bounded P he) G.unit_mem (G.unit_classical (P.W_even he))) hne,
    cost_eigen he' hf⟩

theorem next_least (he : Function.Even P.F) : IsLeast (nextValues P.W G.unit) (p a) := by
  refine ⟨higher P G he (odd_eigen P he) (P.lt_p G.toMode).ne',?_⟩
  rintro b ⟨f,v,hf,hp,ho,hc⟩
  have h := inequality P G he hf
  rw [ho,hc] at h
  apply le_of_mul_le_mul_right _ hp
  simpa using h

include G in
theorem second (he : Function.Even P.F) : IsLeast (spectrum P.W ∩ Ioi l) (p a) :=
  ⟨⟨odd_eigen P he,P.lt_p G.toMode⟩,fun _ hb =>
    (next_least P G he).2 (higher P G he hb.1 (mem_Ioi.mp hb.2).ne')⟩

end StableHeat.Gap

