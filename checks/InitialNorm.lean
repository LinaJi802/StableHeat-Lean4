import checks.InitialMode

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

theorem w_direct (Q : Frame a) (he : 0 < ε) (ht : 0 < t) (hg : Data g) (z) :
    |wScaled a ε g t z| ≤ Form.Z * (t/ε)^Lambda a := by
  have H : Input a (pulse a ε) g := ⟨Q.ha,(pulse_pos a he).le,hg⟩
  obtain ⟨hn,hb⟩ := H.B_bounds ht (√t*z)
  have hz := Form.Z_pos
  have hh := K_pos ht (√t*z)
  rw [gaussian_coordinates he ht,gauged,state,renorm,abs_of_nonneg (by positivity),
    div_rpow ht.le he.le,rpow_neg he.le,div_eq_mul_inv (t^Lambda a)]
  have h₁ := (div_le_one hh).mpr hb
  calc
    _ = Form.Z * (t^Lambda a * (ε^Lambda a)⁻¹) *
           (B a (pulse a ε) g t (√t*z) / K t (√t*z)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁

lemma initial_norm (Q : Frame a) (he : 0 < ε) (hg : Data g)
    {U : GaussianSpace} (hu : ⇑U =ᵐ[m] wScaled a ε g ε) :
    ‖U‖ ≤ Form.Z := by
  have hh : ∀ z, |wScaled a ε g ε z| ≤ Form.Z := by
    intro z
    simpa [div_self he.ne'] using w_direct Q he he hg z
  apply le_of_sq_le_sq _ Form.Z_pos.le
  rw [norm_ae hu]
  have h₁ := normSq_mono ((Lp.memLp _).ae_eq hu) (memLp_const Form.Z) hh
  simpa [normSq,sq] using h₁

theorem norm_from_operator (M : Model a) (he : 0 < ε) (ht : ε ≤ t) (hg : Data g) :
    ∃ h : MemLp (wScaled a ε g t) 2 m, ‖h.toLp _‖ ≤ exp M.fee * Form.Z := by
  let U := (model_flow M he (le_refl ε) ht hg).evolution
  obtain ⟨hu,x,hx,hy⟩ := profile_action M he (le_refl ε) ht hg
  have h := (Lp.memLp _).ae_eq hy
  have h₀ : h.toLp _ = U x := Lp.ext (h.coeFn_toLp.trans hy.symm)
  refine ⟨h,?_⟩
  rw [h₀]
  exact (U.le_opNorm x).trans (mul_le_mul hu
    (initial_norm M.toFrame he hg hx) (norm_nonneg x) (exp_pos _).le)

end StableHeat.Gap

#print axioms StableHeat.Gap.w_direct
#print axioms StableHeat.Gap.initial_norm
#print axioms StableHeat.Gap.norm_from_operator

