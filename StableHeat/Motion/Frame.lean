import StableHeat.Motion.Bell

/-! Physical ground state and uniform upper and lower bounds. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def potential (a t x : ℝ) := StableHeat.W a (x/√t)/t

structure Frame (a : ℝ) where
  ha : a ∈ Ioo (1:ℝ) 2
  G : Ground (StableHeat.W a) (Lambda a)
  A : ℝ
  B : ℝ
  a_pos : 0 < A
  b_pos : 0 < B
  above : ∀ x, G.H x ≤ A*exp (-(2/5)*x^2)
  below : ∀ x, weight x ≤ B*G.H x

lemma frame (ha : a ∈ Ioo (1:ℝ) 2) : Nonempty (Frame a) := by
  obtain ⟨G⟩ := Lambda_ground ha
  obtain ⟨A,hA,he⟩ := G.gaussian (d := 2/5) (by norm_num) (by norm_num)
  let P := canonical a ha
  have hd : AntitoneOn (fun z => StableHeat.W a z - P.w z) (Ici 0) := by
    rw [W_eq ha]
    exact P.W_sub_anti
  have hp := rpow_pos_of_pos (gamma_pos ha) (p a)
  refine ⟨ha,G,A,P.F 0/(γ a ^ p a),hA,div_pos (P.pos 0) hp,he,fun x => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hp]
  exact (P.below x).trans (G.dominates_profile P (canonical_even ha) hd x)

namespace Frame

variable (Q : Frame a)
def H (t x : ℝ) := amp (Lambda a) t * Q.G.H (x/√t)

lemma pos (ht : 0 < t) (x) : 0 < Q.H t x := mul_pos (amp_pos _ ht) (Q.G.H_pos _)
lemma H_thin (ht : 0 < t) (x) : Q.H t x ≤ Q.A*bell (Lambda a) (2/5) t x := by
  rw [H,bell,mul_left_comm Q.A]
  exact mul_le_mul_of_nonneg_left (Q.above _) (amp_pos _ ht).le
lemma H_wide (ht : 0 < t) (x) : Q.H t x ≤ Q.A*wide (Lambda a) t x :=
  (Q.H_thin ht x).trans (mul_le_mul_of_nonneg_left (bell_anti _ ht (by norm_num) _) Q.a_pos.le)
lemma H_le (ht : 0 < t) (x) : Q.H t x ≤ Q.A * amp (Lambda a) t :=
  (Q.H_wide ht x).trans (mul_le_mul_of_nonneg_left (bell_le _ (by norm_num) ht _) Q.a_pos.le)
lemma thin_H (ht : 0 < t) (x) : bell (Lambda a) (1/2) t x ≤ Q.B*Q.H t x := by
  rw [H,bell,mul_left_comm Q.B,show -(1/2:ℝ)*(x/√t)^2 = -((x/√t)^2)/2 by ring]
  exact mul_le_mul_of_nonneg_left (Q.below _) (amp_pos _ ht).le
lemma compact (R : ℝ) :
    ∃ c > 0, ∀ t > 0, ∀ x, |x/√t| ≤ R → c * amp (Lambda a) t ≤ Q.H t x := by
  refine ⟨exp (-(R^2)/2) / Q.B,div_pos (exp_pos _) Q.b_pos,fun t ht x hx => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' Q.b_pos,mul_comm (exp _)]
  refine le_trans ?_ (Q.thin_H ht x)
  apply mul_le_mul_of_nonneg_left _ (amp_pos _ ht).le
  rw [exp_le_exp]
  nlinarith [sq_abs (x/√t),abs_nonneg (x/√t)]
lemma tail (A : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ t > 0, ∀ x, R ≤ |x/√t| → A * Q.H t x ≤ ε * wide (Lambda a) t x := by
  obtain ⟨R,hR,h⟩ := bell_tail (show (1:ℝ)/3 < 2/5 by norm_num) hε (|A| * Q.A)
  refine ⟨R,hR,fun t ht x hx => le_trans ?_ (h _ t ht x hx)⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (Q.H_thin ht x) (Q.pos ht x).le (abs_nonneg _)

include Q in
lemma lam : 0 < Lambda a := (gamma_pos Q.ha).trans (Lambda_bounds Q.ha).1

include Q in
lemma W_bd : Form.Bounded (StableHeat.W a) := by
  rw [W_eq Q.ha]
  exact Form.profile_bounded _ (canonical_even Q.ha)

include Q in
lemma W_pos (x) : 0 < StableHeat.W a x := by
  rw [W_eq Q.ha]
  exact (canonical a Q.ha).W_pos x

include Q in
lemma rate (hs : 0 < s) (T) : RateOn s T (potential a) :=
  ⟨fun _ hr _ => (div_pos (Q.W_pos _) (hs.trans_le hr.1)).le,
    StableHeat.W a 0/s,(div_pos (Q.W_pos _) hs).le,fun _ hr _ =>
      (div_le_div_of_nonneg_left (Q.W_pos _).le hs hr.1).trans
        (div_le_div_of_nonneg_right ((le_abs_self _).trans (Q.W_bd.bound _)) hs.le)⟩

lemma eig (hs : 0 < s) (hst : s ≤ t) : Killed s t (potential a) Q.H := by
  have he : Function.Even (StableHeat.W a) := by
    rw [W_eq Q.ha]; exact (canonical a Q.ha).W_even (canonical_even Q.ha)
  simpa only [one_mul,H,amp,potential,Killed] using!
    segment ((Q.G.H_stationary Q.W_bd he).pure 1) hs hst

lemma bb (ht : 0 < t) : BB (Q.H t) := (Q.eig ht le_rfl).seg.bb _ (by simp)

lemma cutoff (hε : 0 < ε) :
    ∃ C > 0, ∀ t > 0, ∀ x,
      Q.H t x ≤ C * bell (Lambda a) (1/2) t x + ε * wide (Lambda a) t x := by
  obtain ⟨R,hR,h⟩ := Q.tail 1 hε
  refine ⟨Q.A * exp ((1/2-2/5)*R^2),mul_pos Q.a_pos (exp_pos _),fun t ht x => ?_⟩
  rcases le_total |x/√t| R with hx|hx
  · rw [mul_assoc]
    exact le_add_of_le_of_nonneg ((Q.H_thin ht x).trans
      (mul_le_mul_of_nonneg_left (bell_inside _ (by norm_num) ht hx) Q.a_pos.le))
      (mul_pos hε (bell_pos _ _ ht _)).le
  · exact le_add_of_nonneg_of_le (mul_pos (mul_pos Q.a_pos (exp_pos _)) (bell_pos _ _ ht _)).le
      (by simpa using h _ ht x hx)

lemma drift : ∃ C > 0, ∀ s > 0, ∀ x,
    P (2*s-s) (wide (Lambda a) s) x ≤ C * Q.H (2*s) x + 1/8 * wide (Lambda a) (2*s) x := by
  let A := 2^Lambda a * √(3/2)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨R,hR,h⟩ := bell_tail (show (1:ℝ)/3 < 2/5 by norm_num) (show (0:ℝ) < 1/8 by norm_num) A
  obtain ⟨c,hc,h₁⟩ := Q.compact R
  refine ⟨A/c,div_pos hA hc,fun s hs x => (heat_wide_two _ hs x).trans ?_⟩
  have ht : 0 < 2*s := by linarith
  rcases le_total |x/√(2*s)| R with hx|hx
  · apply le_add_of_le_of_nonneg _ (mul_pos (by norm_num) (bell_pos _ _ ht _)).le
    apply (mul_le_mul_of_nonneg_left (bell_le _ (show (0:ℝ) ≤ 2/5 by norm_num) ht _) hA.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (h₁ _ ht _ hx) (div_pos hA hc).le)
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  · exact le_add_of_nonneg_of_le (mul_pos (div_pos hA hc) (Q.pos ht _)).le (h _ _ ht _ hx)

end Frame
end StableHeat.Mix
