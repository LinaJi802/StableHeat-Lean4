import StableHeat.Linear.Derivatives
import StableHeat.Linear.Killing

/-! Dilation and translation to a strip beginning at normalized time one. -/
noncomputable section
namespace StableHeat.Linear
open Real Set Heat
variable {a s t H η L D c d : ℝ} {u : SpaceTime}

def scaled (a H η : ℝ) (u : SpaceTime) (r y : ℝ) :=
  H^p a * u (H*r-η) (√H*y)

lemma later (hH : 0 < H) (he : H = s+η) (ht : 1 < t) : s < H*t-η := by
  linarith only [he,mul_lt_mul_of_pos_left ht hH]

def scale (a : ℝ) (hH : 0 < H) (he : H = s+η) (h : ClassicalHeat s u) :
    ClassicalHeat 1 (scaled a H η u) where
  X r x := H^p a * (h.X (H*r-η) (√H*x) * √H)
  XX r x := H^p a * (h.XX (H*r-η) (√H*x) * H)
  T r x := H^p a * (h.T (H*r-η) (√H*x) * H)
  cont := by
    let f := fun z : ℝ × ℝ => (H*z.1-η,√H*z.2)
    have hf : Continuous f := by unfold f; fun_prop
    have hm : MapsTo f (Ici (1:ℝ) ×ˢ univ) (Ici s ×ˢ univ) := by
      intro z hz
      refine ⟨?_,trivial⟩
      change s ≤ H*z.1-η
      linarith only [he,mul_le_mul_of_nonneg_left (show 1 ≤ z.1 from hz.1) hH.le]
    exact continuousOn_const.mul (h.cont.comp hf.continuousOn hm)
  dx r hr x := by
    have hx : HasDerivAt (fun y => √H*y) (√H) x := by
      simpa using (hasDerivAt_id' x).const_mul (√H)
    exact ((h.dx _ (later hH he hr) _).comp _ hx).const_mul _
  dxx r hr x := by
    have hx : HasDerivAt (fun y => √H*y) (√H) x := by
      simpa using (hasDerivAt_id' x).const_mul (√H)
    apply ((((h.dxx _ (later hH he hr) _).comp _ hx).mul_const (√H)).const_mul
      (H^p a)).congr_deriv
    rw [mul_assoc _ (√H),mul_self_sqrt hH.le]
  dt r hr x := by
    have ht : HasDerivAt (fun z => H*z-η) H r := by
      simpa using ((hasDerivAt_id' r).const_mul H).sub_const η
    exact ((h.dt _ (later hH he hr) (√H*x)).comp r ht).const_mul _

lemma scale_bound (a : ℝ) (hH : 0 < H) (he : H = s+η) (h : UpperOnStrips s u) :
    UpperOnStrips 1 (scaled a H η u) := by
  intro T hT
  obtain ⟨B,hB⟩ := h (H*T-η) (by linarith only [he,mul_le_mul_of_nonneg_left hT hH.le])
  refine ⟨H^p a*B,fun r hr x => mul_le_mul_of_nonneg_left (hB _ ?_ _) (rpow_nonneg hH.le _)⟩
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_left hr.1 hH.le],
    sub_le_sub (mul_le_mul_of_nonneg_left hr.2 hH.le) le_rfl⟩

lemma scale_sub (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) (he : H = s+η)
    (hL : 0 ≤ L) (h : ClassicalHeat s u)
    (hs : ∀ r > s, ∀ x, h.residual r x ≤ -(kill a L (r+η) x*u r x))
    (ht : 1 < t) (x) :
    (scale a hH he h).residual t x ≤ -(kill a (L*H^γ a) t x * scaled a H η u t x) := by
  have hp := zero_lt_one.trans ht
  rw [kill_scaled ha hL hH hp,scaled]
  have e := hs _ (later hH he ht) (√H*x)
  rw [sub_add_cancel] at e
  have e' := mul_le_mul_of_nonneg_left e (mul_pos (rpow_pos_of_pos hH (p a)) hH).le
  simp only [ClassicalHeat.residual,scale] at e' ⊢
  linarith only [e']

end StableHeat.Linear
