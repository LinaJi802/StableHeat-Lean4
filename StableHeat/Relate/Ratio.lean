import StableHeat.Relate.Middle

/-! A common multiplier for both second-scale choices. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


variable {R : ℝ}

lemma fraction (h : 0 ≤ x) (h' : x ≤ y) : ∃ p ∈ Icc (0:ℝ) 1, x = p*y := by
  rcases (h.trans h').eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  · exact ⟨x/y,⟨div_nonneg h e.le,(div_le_one e).mpr h'⟩,(div_mul_cancel₀ x e.ne').symm⟩

lemma abs_pair {X Y Z p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hf : |X-p*Z| ≤ b) (hg : |Y-Z| ≤ b) : |X-p*Y| ≤ 2*b := by
  rw [show X-p*Y = (X-p*Z)-p*(Y-Z) by ring,two_mul]
  refine (abs_sub _ _).trans (add_le_add hf ?_)
  rw [abs_mul,abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hg

namespace Model
variable (M : Model a)

lemma drop_test (H : Hit a ε δ) (hh : ε ≤ h) (I : Window h l)
    (hf : Data f) (J : Local a R 1 l g) (x) :
    |flow a ε δ (fun y => f y + g y) I.t x - flow a ε δ f I.t x| ≤
      a*M.edge * I.err a * wide (Lambda a) I.t x := by
  have hp := zero_lt_one.trans M.ha.1
  have h₁ := H.initial hf J I.tpos x
  rw [one_rpow,mul_one,I.right] at h₁
  have he := loss' (mul_pos hp I.pos.1).le (H.nn hf I.tpos x)
    (H.nn (hf.add J.hg) I.tpos x) h₁
  rw [abs_of_nonpos (sub_nonpos.mpr (H.mono hf J.hg I.tpos _)),neg_sub]
  refine he.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (I.err_linear M.ha) hp.le)
    (M.wide_upper H hf ((hh.trans I.hs).trans I.st) x)
    (H.nn hf I.tpos _) (mul_pos hp (I.err_pos a)).le).trans ?_)
  exact le_of_eq (by ring)

include M in
lemma ratio (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {ε δ h l f}, Hit a ε δ → ε ≤ h → ∀ I : Window h l, Local a R 1 h f →
      ∃ p ∈ Icc (0:ℝ) 1, ∀ g, Local a R 1 l g → ∀ x,
      |flow a ε δ (fun y => f y+g y) I.t x - p * flow a ε δ g I.t x| ≤
        C*I.err a*wide (Lambda a) I.t x := by
  obtain ⟨C,hC,h⟩ := M.middle hR
  let B := 1+M.A/M.G.H 0
  have hA := M.a_pos
  have hG := M.G.H_pos 0
  have hB : 0 < B := by unfold B; positivity
  have hE := M.edge_pos
  have ha := zero_lt_one.trans M.ha.1
  refine ⟨2*(a*M.edge+B*C),by positivity,?_⟩
  intro ε δ h₁ h₂ f H hh I J
  have h₀ := Local.none a hR I.hh
  obtain ⟨p,hp,he⟩ := fraction (H.nn J.hg I.tpos 0) (H.le_zero J.hg I.tpos 0)
  refine ⟨p,hp,fun g J' x => ?_⟩
  have ht := I.tpos
  have hi := I.err_pos a
  have hu {F : ℝ → ℝ} (hF : Local a R 1 h₁ F) :
      |flow a ε δ (fun y => F y+g y) I.t x -
        (flow a ε δ F I.t 0 / M.H I.t 0) * M.H I.t x| ≤
        (a*M.edge+B*C)*I.err a*wide (Lambda a) I.t x := by
    have hx := anchored ht (h H hh I hF) (mul_pos hC hi).le x
    apply (abs_sub_le _ (flow a ε δ F I.t x) _).trans
    refine (add_le_add (M.drop_test H hh I hF.hg J' x) hx).trans ?_
    unfold B
    exact le_of_eq (by ring)
  have h₂' := hu h₀
  simp only [zero,zero_add] at h₂'
  have h₁' := hu J
  rw [he,mul_div_assoc,mul_assoc p] at h₁'
  rw [mul_assoc 2,mul_assoc 2]
  exact abs_pair hp h₁' h₂'

lemma keep (hε : 0 < ε) (hs : ε ≤ s) (hst : s ≤ t)
    (hw : RateOn s t V) (hw' : RateOn s t W)
    (h : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ V r y)
    (h' : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ W r y)
    (hu : Killed s t V u) (hv : Killed s t W v)
    (hn : ∀ r ∈ Icc s t, ∀ y, 0 ≤ u r y)
    (hn' : ∀ r ∈ Icc s t, ∀ y, 0 ≤ v r y)
    (hD : 0 ≤ D) (hc : Cost s t V W D) (hc' : Cost s t W V D) (hC : 0 ≤ C)
    (h₀ : ∀ y, |u s y - v s y| ≤ C * wide (Lambda a) s y) (x)
    (hx : u t x ≤ M.edge * wide (Lambda a) t x)
    (hy : v t x ≤ M.edge * wide (Lambda a) t x) :
    |u t x - v t x| ≤ (D*M.edge + M.pay*C)*wide (Lambda a) t x := by
  have h₁ := M.transfer hε hs hst hw h hu hv hn' hD hc hC
    (fun y => (abs_le.mp (h₀ y)).2) x (hn _ (right_mem_Icc.mpr hst) _)
  have h₂ := M.transfer hε hs hst hw' h' hv hu hn hD hc' hC
    (fun y => by rw [← neg_sub]; exact (abs_le'.mp (h₀ y)).2)
    x (hn' _ (right_mem_Icc.mpr hst) _)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hx hD,
    mul_le_mul_of_nonneg_left hy hD]

end Model
end StableHeat.Mix
