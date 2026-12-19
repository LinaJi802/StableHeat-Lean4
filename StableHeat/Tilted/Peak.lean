import StableHeat.Tilted.Location

/-! Exact heat convolution and time modulus at the peak of a Gaussian. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {ξ : ℝ}

lemma window_halo (hd : 0 < d) (hh : 0 < h) (ξ y) :
    window d h ξ y = halo (h/d) (y-ξ) := by
  unfold window halo
  rw [div_pow,sq_sqrt hh.le]
  congr 1; field_simp

lemma heat_window (hd : 0 < d) (hh : 0 < h) (ht : 0 ≤ t) (ξ x) :
    Heat.P t (window d h ξ) x =
      √(h/d/2)/√(t+h/d/2) * halo (h/d+2*t) (x-ξ) := by
  have hp := P_K ht (show 0 < h/d/2 by positivity) x ξ
  have hm : 0 < h/d := by positivity
  rw [funext (window_halo hd hh ξ),funext (fun y => halo_repr hm (y-ξ)),
    P_scale,hp,halo_repr (show 0 < h/d+2*t by positivity),
    show (h/d+2*t)/2 = t+h/d/2 by ring]
  have hz := Form.Z_pos
  field_simp

def peak (D t : ℝ) := √D/√(t+D)
lemma peak_mem (hD : 0 < D) (ht : 0 ≤ t) : peak D t ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold peak; positivity,(div_le_one (by positivity : 0 < √(t+D))).mpr
    (sqrt_le_sqrt (le_add_of_nonneg_left ht))⟩

lemma peak_change (hD : 0 < D) (hs : 0 ≤ s) (ht : s ≤ t) :
    peak D s ≤ peak D t + (t-s)/D := by
  let f := √(s+D)/√(t+D)
  have hs' : 0 < s+D := by positivity
  have ht' : 0 < t+D := hs'.trans_le (by linarith)
  have hf : 0 ≤ f := by unfold f; positivity
  have hg : f ≤ 1 := (div_le_one (by positivity : 0 < √(t+D))).mpr
    (sqrt_le_sqrt (by linarith))
  have he : peak D t = peak D s * f := by
    unfold peak f; field_simp
  have hi : 1-f ≤ (t-s)/D := by
    apply le_trans (b := 1-f^2) (by nlinarith)
    rw [show f^2 = (s+D)/(t+D) by unfold f; rw [div_pow,sq_sqrt hs'.le,sq_sqrt ht'.le],
      show 1-(s+D)/(t+D) = (t-s)/(t+D) by field_simp; ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht) hD (le_add_of_nonneg_left (hs.trans ht))
  rw [he]
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr hg) (peak_mem hD hs).2]

def broad (δ h ξ : ℝ) := window (δ/2) h ξ
lemma broad_data (hd : 0 < δ) (h ξ) : Data (broad δ h ξ) := window_data (by positivity) h ξ

lemma broad_at (hd : 0 < δ) (hh : 0 < h) (ht : 0 ≤ t) (ξ) :
    Heat.P t (broad δ h ξ) ξ = peak (h/δ) t := by
  rw [broad,heat_window (by positivity) hh ht,sub_self,show halo (h/(δ/2)+2*t) 0 = 1 by
    simp [halo],mul_one,show h/(δ/2)/2 = h/δ by ring,peak]

lemma broad_start (hd : 0 < δ) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) h) (ξ) :
    1-Heat.P T (broad δ h ξ) ξ ≤ δ := by
  rw [broad_at hd hh ht.1]
  have hm : 0 < h/δ := by positivity
  have he := peak_change hm le_rfl ht.1
  have he' : peak (h/δ) 0 = 1 := by rw [peak,zero_add,div_self (by positivity)]
  have hu : T/(h/δ) ≤ δ := by rw [div_le_iff₀ hm]; field_simp; exact ht.2
  rw [he',sub_zero] at he
  linarith

lemma broad_early (hd : δ ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hr : r ∈ Icc (0:ℝ) T) (ξ y) :
    Heat.P (T-r) (broad δ h ξ) y ≤ Heat.P T (broad δ h ξ) ξ + r/h := by
  have hp := hd.1
  have hn := sub_nonneg.mpr hr.2
  rw [broad_at hp hh (hr.1.trans hr.2),broad,heat_window (by positivity) hh hn,
    show h/(δ/2)/2 = h/δ by ring]
  refine (mul_le_of_le_one_right (by positivity) (halo_le (by positivity) _)).trans
    ((peak_change (by positivity : 0 < h/δ) hn (by linarith [hr.1] : T-r ≤ T)).trans ?_)
  rw [sub_sub_cancel]
  exact add_le_add_right (div_le_div_of_nonneg_left hr.1 hh
    (le_div_self hh.le hp hd.2)) _

end StableHeat.Growth
