import StableHeat.Heat.Slopes

/-!
# First, strictly positive, rate of decay of the point-source deficit

The lower Gaussian estimate for the finite solution increases the potential
by a positive multiple of the Gaussian weight. This gives a strict spectral gain.
-/
noncomputable section
namespace StableHeat.Profile
open Set Real MeasureTheory Filter Topology Heat Shooting
variable {a t : ℝ} (P : Profile a)

def gap (t x : ℝ) := P.selfsimilar t x - pointV a 1 t x
def changeGap (t x : ℝ) := reaction a P.selfsimilar t x - reaction a (pointV a 1) t x

lemma gap_traj (he : Function.Even P.F) : Trajectory P.gap P.changeGap :=
  (P.trajectory he).sub ((point_mild P.range_a zero_le_one).trajectory P.range_a
    (Free.of_point zero_le_one))

lemma gap_nn (he : Function.Even P.F) (ht : 0 < t) (x) : 0 ≤ P.gap t x :=
  sub_nonneg.mpr (P.dominates he zero_le_one ht x)

lemma gap_zero (x : ℝ) : P.gap 1 x ≤ P.F x := by
  rw [gap,P.self_one]
  exact sub_le_self _ ((point_mild P.range_a zero_le_one).nn _ zero_lt_one _)

lemma finite_le (he : Function.Even P.F) (ht : 0 < t) (x) : finiteProfile a t x ≤ P.F x := by
  simpa only [finiteProfile,P.self_one] using P.dominates he (rpow_nonneg ht.le (γ a)) zero_lt_one x

lemma gap_rescale (ht : 0 < t) (x : ℝ) : P.gap t x =
    t^(-p a) * (P.F (x/√t) - finiteProfile a t (x/√t)) := by
  rw [gap,selfsimilar,finite_eq P.range_a ht,mul_sub]

lemma change_rescale (ht : 0 < t) (x) : P.changeGap t x =
    -(t^(-p a)/t * (P.F (x/√t)^a - finiteProfile a t (x/√t)^a)) := by
  have e : (t^(-p a))^a = t^(-p a) / t := by
    rw [← rpow_mul ht.le,show -p a * a = -p a + (-1) by linarith [p_mul P.range_a.1],
      rpow_add ht,rpow_neg ht.le (1:ℝ),rpow_one,div_eq_mul_inv]
  rw [changeGap,reaction,reaction,finite_eq P.range_a ht,selfsimilar,
    mul_rpow (rpow_nonneg ht.le _) (P.pos _).le,
    mul_rpow (rpow_nonneg ht.le _) (finite_nonneg P.range_a ht _),e]
  ring

structure Improvement where
  W : ℝ → ℝ
  l : ℝ
  G : Ground W l
  gain : γ a < l
  bd : Form.Bounded W
  even : Function.Even W
  nn : ∀ x, 0 ≤ W x
  anti : AntitoneOn (fun z => W z - P.w z) (Ici 0)
  secant : ∀ r ≥ 1, ∀ z, W z * (P.F z - finiteProfile a r z) ≤
    P.F z ^ a - finiteProfile a r z ^ a

lemma improve (he : Function.Even P.F) : Nonempty P.Improvement := by
  obtain ⟨B,hB,hb⟩ := finite_lower P.range_a
  let δ := (a-1)*(P.F 0)^(a-1-1)*B
  have hδ : 0 < δ := mul_pos (mul_pos (sub_pos.mpr P.range_a.1)
    (rpow_pos_of_pos (P.pos _) _)) hB
  let W := fun x => P.w x + δ*weight x
  have ha (x) : P.w x < W x := lt_add_of_pos_right _ (mul_pos hδ (weight_pos x))
  have hp (x) : 0 ≤ W x := ((P.w_pos x).trans (ha x)).le
  have hc : Continuous W := P.continuous_w.add (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt))
  have hw : AntitoneOn weight (Ici 0) := by
    intro x hx y hy hxy
    exact exp_le_exp.mpr (by linarith [(sq_le_sq₀ (mem_Ici.mp hx) (mem_Ici.mp hy)).mpr hxy])
  have hanti : AntitoneOn W (Ici 0) := fun _ hx _ hy hxy =>
    add_le_add (P.w_anti hx hy hxy) (mul_le_mul_of_nonneg_left (hw hx hy hxy) hδ.le)
  have hev : Function.Even W := by intro x; simp [W,w,weight,he x]
  have hbd : Form.Bounded W := by
    refine ⟨hc,fun x => ?_⟩
    rw [abs_of_nonneg (hp _)]
    rcases le_total 0 x with hx|hx
    · exact hanti self_mem_Ici hx hx
    · rw [← hev x]
      exact hanti self_mem_Ici (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
  obtain ⟨l,_,⟨G⟩⟩ := ground_exists hc (fun x _ => hp x) hanti
  have hg : γ a < l := G.toMode.lt P.baseMode (fun x _ => ha x)
  refine ⟨⟨W,l,G,hg,hbd,hev,hp,?_,?_⟩⟩
  · intro x hx y hy hxy
    simp only [W,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hw hx hy hxy) hδ.le
  intro r hr z
  have h₀ := zero_lt_one.trans_le hr
  have hh := slope_improved P.range_a (finite_nonneg P.range_a h₀ z)
    (P.finite_le he h₀ z) (P.le_center he z) (hb r hr z)
  simpa only [W,w,δ,mul_assoc] using hh

namespace Improvement
variable {P} (I : P.Improvement)

lemma source (ht : 1 ≤ t) (x : ℝ) :
    P.changeGap t x ≤ -(I.W (x/√t)/t * P.gap t x) := by
  have h₀ := zero_lt_one.trans_le ht
  rw [P.change_rescale h₀,P.gap_rescale h₀]
  have he := mul_le_mul_of_nonneg_left (I.secant _ ht (x/√t))
    (div_nonneg (rpow_nonneg h₀.le (-p a)) h₀.le)
  simp only [div_eq_mul_inv] at he ⊢
  linarith

theorem compare (he : Function.Even P.F) (ht : 1 ≤ t) (x) :
    P.gap t x ≤ P.F 0 * t^(-(I.l+1/2)) * I.G.H (x/√t) := by
  have hh := (I.G.H_stationary I.bd I.even).pure (P.F 0)
  have h₀ : 0 ≤ I.W 0 := I.nn _
  apply (P.gap_traj he).linear hh (W := fun r y => I.W (y/√r)/r)
    zero_lt_one ht h₀ _ _ (fun _ hr y => I.source hr.1 y) (fun _ _ _ => le_rfl) x
  · intro y
    simpa using (P.gap_zero y).trans (I.G.dominates_profile P he I.anti y)
  · intro r hr y
    have hp := zero_lt_one.trans_le hr.1
    have hy := I.nn (y/√r)
    exact ⟨div_nonneg hy hp.le, (div_le_self hy hr.1).trans
      ((le_abs_self _).trans (I.bd.bound _))⟩

end Improvement

theorem preliminary_decay (he : Function.Even P.F) :
    ∃ R > 0, ∃ C > 0, ∀ t ≥ 1, ∀ x, P.gap t x ≤ C*t^(-p a-R) := by
  obtain ⟨I⟩ := P.improve he
  obtain ⟨B,hB,hb⟩ := I.G.gaussian (d := 1/3) (by norm_num) (by norm_num)
  refine ⟨I.l-γ a,sub_pos.mpr I.gain,P.F 0*B,mul_pos (P.pos _) hB,fun t ht x => ?_⟩
  have hp := zero_lt_one.trans_le ht
  apply (I.compare he ht x).trans
  have e (z) : I.G.H z ≤ B := (hb z).trans (mul_le_of_le_one_right hB.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))
  rw [show -p a-(I.l-γ a) = -(I.l+1/2) by unfold γ; ring, mul_right_comm (P.F 0) B]
  exact mul_le_mul_of_nonneg_left (e _) (mul_pos (P.pos _) (rpow_pos_of_pos hp _)).le

end StableHeat.Profile
