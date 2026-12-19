import StableHeat.Relate.Ratio

/-! Uniform separation of the two test scales, for the positive secants. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


variable {R : ℝ}

lemma omega_le_rho (ha : a ∈ Ioo (1:ℝ) 2) : omega a ≤ ρ a (Lambda a) := by
  have he := (omega_bounds ha).2.1
  unfold θ at he
  nlinarith [ha.2,(rates ha).1]

namespace Model
variable (M : Model a)
include M in
theorem rank (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {ε δ h l f}, Hit a ε δ → ε ≤ h → h ≤ l → Local a R 1 h f →
      ∃ p ∈ Icc (0:ℝ) 1, ∀ T ≥ l, ∀ g, Local a R 1 l g → ∀ x,
       |flow a ε δ (fun y => f y+g y) T x - p * flow a ε δ g T x| ≤
        C*(h/l)^omega a*wide (Lambda a) T x := by
  obtain ⟨C,hC,hc⟩ := M.ratio hR
  have hL := M.lateFee_pos hR
  have hE := M.edge_pos
  have hP := M.pay_pos
  refine ⟨M.lateFee R*M.edge + M.pay*C,by positivity,?_⟩
  intro ε δ h l f H hh hl J
  obtain ⟨I⟩ := window J.hh hl
  obtain ⟨p,hp,he⟩ := hc H hh I J
  refine ⟨p,hp,?_⟩
  intro T hT g J' x
  have ht := I.tpos
  have hst := I.tl.trans hT
  have hs := (hh.trans I.hs).trans I.st
  have hi := I.err_pos a
  have hg := J'.hg.add J.hg
  have hu := H.killed hg ht hst
  have hv := (H.killed J'.hg ht hst).scale ht p
  have hn r (hr : r ∈ Icc I.t T) y := H.nn hg (ht.trans_le hr.1) y
  have hn' r (hr : r ∈ Icc I.t T) y :=
    mul_nonneg hp.1 (H.nn J'.hg (ht.trans_le hr.1) y)
  have h₀ : Cost I.t T (hazard a ε δ (fun y => g y + f y)) (hazard a ε δ g)
      (M.lateFee R * I.err a) := by
    refine (Cost.of_le ?_).mono (mul_pos hL hi).le
    intro r hr y
    exact ((H.inputF J'.hg).rates_add J.hg H.pos.le (ht.trans_le hr.1) y).1
  have h₁ := M.after H J'.hg J hh ht hst
  rw [one_rpow,mul_one] at h₁
  have h₂ := h₁.mono (mul_le_mul_of_nonneg_left (I.err_late M.ha) hL.le)
  have h₃ := he g J'
  rw [show (fun y => f y+g y) = (fun y => g y+f y) by ext; ring] at h₃ ⊢
  have hx := M.keep H.small.1 hs hst (H.rate hg ht T) (H.rate J'.hg ht T)
    (fun _ hr => H.floor hg (ht.trans_le hr.1)) (fun _ hr => H.floor J'.hg (ht.trans_le hr.1))
    hu hv hn hn' (mul_pos hL hi).le h₀ h₂ (mul_pos hC hi).le h₃ x
    (M.wide_upper H hg (hs.trans hst) _)
    ((mul_le_of_le_one_left (H.nn J'.hg (ht.trans_le hst) x) hp.2).trans
      (M.wide_upper H J'.hg (hs.trans hst) _))
  rw [I.err_eq] at hx
  exact hx.trans (le_of_eq (by ring))

lemma response_end (hε : 0 < ε) (hh : ε ≤ h) (hl : h ≤ l) (hl' : l ≤ 1)
    (hf : Data f) (J : Local a R L h g) (ht : 1 ≤ T) (x) :
    Y a (pulse a ε) (fun y => f y+g y) T x - Y a (pulse a ε) f T x ≤
      M.responseC R * L * (h/l)^omega a := by
  have ht' := zero_lt_one.trans_le ht
  have hh' := J.hh
  have hp := hh'.trans_le hl
  have hL := J.hL
  have hC := M.response_pos J.hR
  refine (M.response hε hh le_rfl hf J ht' x).trans ?_
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ M.responseC R * L * h^ρ a (Lambda a))
    (rpow_le_one_of_one_le_of_nonpos ht (by linarith [M.lam]))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (rpow_le_rpow_of_exponent_ge hh' (hl.trans hl') (omega_le_rho M.ha)).trans
    (rpow_le_rpow hh'.le (le_div_self hh'.le hp hl') (omega_bounds M.ha).1.le)

end Model
end StableHeat.Mix
