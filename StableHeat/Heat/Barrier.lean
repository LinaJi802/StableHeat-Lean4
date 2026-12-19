import StableHeat.Heat.Profile
import StableHeat.Form.Rayleigh

/-!
# Gaussian barriers supplied by ground states

An antitone change of potential orders the normalized positive eigenfunctions.
This pointwise comparison replaces a spectral expansion in the deficit estimate.
-/
noncomputable section
namespace StableHeat
open Real Set Filter Topology MeasureTheory
variable {V W : ℝ → ℝ} {l m : ℝ}

theorem Mode.ordered_ratio (G : Mode V l) (H : Mode W m)
    (hd : AntitoneOn (fun y => V y - W y) (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    H.g x / G.g x ≤ H.g 0 / G.g 0 := by
  have hw (t) (ht : 0 ≤ t) : wr H.g H.v G.g G.v t ≤ 0 := by
    rcases le_total (V t-W t) (l-m) with hlo|hhi
    · apply wr_bound H.finite G.finite ht
      intro y hy
      apply H.eqn.wr_nondecreasing G.eqn hy (fun _ hz => ht.trans hz.1)
      intro z hz
      have hz0 := ht.trans hz.1.le
      have he : V z - W z ≤ V t - W t := hd ht hz0 hz.1.le
      exact mul_nonneg (mul_pos (H.pos _ hz0) (G.pos _ hz0)).le (by linarith)
    · have e := G.eqn.wr_nondecreasing H.eqn ht Icc_subset_Ici_self (fun z hz =>
        mul_nonneg (mul_pos (G.pos _ hz.1.le) (H.pos _ hz.1.le)).le
          (sub_nonneg.mpr (by
            have he : V t - W t ≤ V z - W z := hd hz.1.le ht hz.2.le
            linarith)))
      unfold wr at *
      rw [H.flat,G.flat] at e
      linarith
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv hx (f := fun t => -(H.g t/G.g t))
    (fun t ht => ((H.eqn.continuous t ht.1).div (G.eqn.continuous t ht.1)
      (G.pos t ht.1).ne').neg.mono Icc_subset_Ici_self) ?_
  intro t ht
  have hs : Ici (0:ℝ) ∈ 𝓝 t := mem_of_superset (Ioi_mem_nhds ht.1) Ioi_subset_Ici_self
  have h₁ := (H.eqn.dg t ht.1.le).hasDerivAt hs
  have h₂ := (G.eqn.dg t ht.1.le).hasDerivAt hs
  refine ⟨_,(h₁.div h₂ (G.pos t ht.1.le).ne').neg,neg_nonneg.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (nonpos_of_mul_nonpos_right (hw t ht.1.le) (weight_pos t)) (sq_nonneg _)

namespace Shooting.Ground
variable (G : Ground V l)

def H (x : ℝ) := weight x * G.ψ x
def Hd (x : ℝ) := (G.U x - x) * G.H x

lemma H_pos (x) : 0 < G.H x := mul_pos (weight_pos _) (G.ψ_pos _)
lemma H_even : Function.Even G.H := by intro x; simp [H,weight,G.ψ_even x]

lemma dH (x) : HasDerivAt G.H (G.Hd x) x := by
  apply ((weight_deriv x).mul (G.dψ x)).congr_deriv
  rw [G.D_eq,Hd,H]
  ring

lemma ddH (he : Function.Even V) (x) :
    HasDerivAt G.Hd (2*(V x-(l+1/2))*G.H x-x*G.Hd x) x := by
  apply (((G.dU he x).sub (hasDerivAt_id' x)).mul (G.dH x)).congr_deriv
  simp only [Pi.sub_apply,Hd]
  ring

lemma gaussian {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    ∃ C > 0, ∀ x, G.H x ≤ C*exp (-d*x^2) := by
  let c := 1-2*d
  have hc : 0 < c := by unfold c; linarith
  have hc' : c < 1 := by unfold c; linarith
  have h2 := mul_pos hc (sub_pos.mpr hc')
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((2*V 0+c)/(c*(1-c)))))).exists
  have h3 : 2*V 0+c < c*(1-c)*R^2 := (div_lt_iff₀' h2).mp hR'
  let f := fun x => G.H x * exp (d*x^2)
  have df (x) := (G.dH x).mul (dexp_quad d x)
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (f := f) (fun t _ => (df t).continuousAt.continuousWithinAt)
  refine ⟨f z, mul_pos (G.H_pos z) (exp_pos _), fun t => ?_⟩
  have absH : G.H |t| = G.H t := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,G.H_even t]
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),
    ← absH,← sq_abs t]
  rcases le_total |t| R with h | h
  · exact hmax (show |t| ∈ Icc (0:ℝ) R from ⟨abs_nonneg _,h⟩)
  apply le_trans _ (hmax (right_mem_Icc.mpr hR))
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv h (f := fun x => -f x)
    (fun x _ => (df x).neg.continuousAt.continuousWithinAt) ?_
  intro x hx
  have x0 := hR.trans hx.1.le
  refine ⟨_,(df x).neg,?_⟩
  have h4 := G.bounds.slope c hc hc' x x0 (h3.trans_le
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR x0).mpr hx.1.le) h2.le))
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos (G.H_pos x) (exp_pos (d*x^2))).le
  unfold c at h5
  rw [Hd,U,oddMirror,ite_eq_left x0]
  linarith

lemma H_stationary (hV : Form.Bounded V) (he : Function.Even V) :
    Heat.Stationary G.H V (l+1/2) := by
  obtain ⟨C,hC,h⟩ := G.gaussian (d := 1/3) (by norm_num) (by norm_num)
  have hp : 0 ≤ V 0 := (abs_nonneg _).trans (hV.bound 0)
  refine Heat.stationary_of_bounds G.dH (G.ddH he) hV G.H_pos hC
    (by norm_num : (0:ℝ) < 1/3) (show 0 ≤ V 0 + 1 by linarith) h ?_
  intro x
  rw [Hd,abs_mul,abs_of_pos (G.H_pos x)]
  apply mul_le_mul_of_nonneg_right _ (G.H_pos x).le
  have hb (r) (hr : 0 ≤ r) : |G.U r-r| ≤ r + (V 0+1) := by
    rw [U,oddMirror,ite_eq_left hr]
    exact abs_le.mpr ⟨by linarith [G.bounds.nonneg _ hr],by linarith [G.bounds.upper _ hr]⟩
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact hb x hx
  · have e := hb (-x) (neg_nonneg.mpr hx)
    rw [G.U_odd x,show -G.U x - -x = -(G.U x-x) by ring,abs_neg] at e
    rwa [abs_of_nonpos hx]

lemma dominates_profile {a : ℝ} (P : Profile a) (he : Function.Even P.F)
    (hd : AntitoneOn (fun x => V x - P.w x) (Ici 0)) (x) :
    P.F x ≤ P.F 0 * G.H x := by
  have aux (z) (hz : 0 ≤ z) : P.F z ≤ P.F 0 * G.H z := by
    have h := G.toMode.ordered_ratio P.baseMode hd hz
    change P.conjF z / G.g z ≤ P.conjF 0 / G.g 0 at h
    rw [Profile.conjF,Profile.conjF,g_zero,div_one,div_le_iff₀ (G.g_pos _)] at h
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,exp_zero,one_mul] at h
    rw [H,ψ,mirror,abs_of_nonneg hz,weight,show -(z^2)/2 = -((1/2)*z^2) by ring,exp_neg]
    field_simp
    rw [show (1/2:ℝ)*z^2 = z^2/2 by ring] at h
    linarith
  rcases le_total 0 x with hx|hx
  · exact aux _ hx
  · simpa only [he x,G.H_even x] using aux _ (neg_nonneg.mpr hx)

end Shooting.Ground
end StableHeat
