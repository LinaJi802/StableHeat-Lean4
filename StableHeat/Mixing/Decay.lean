import StableHeat.Mixing.Harris

/-! Exponential convergence in similarity time on the quotient by the ground state. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def near (Q : Frame a) (t : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  ∃ c, ∀ x, |f x - c*Q.H t x| ≤ D * wide (Lambda a) t x

def Decay (Q : Frame a) (d : ℝ) :=
  ∃ C > 0, ∀ {s t : ℝ} {u : SpaceTime}, 0 < s → s ≤ t → Killed s t (potential a) u →
    ∀ D > 0, (∀ x, |u s x| ≤ D * wide (Lambda a) s x) →
      near Q t (u t) (C * (s/t)^d * D)

lemma near.mono {Q : Frame a} (h : near Q t f C) (ht : 0 < t) (he : C ≤ D) :
    near Q t f D := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x => (hc _).trans (mul_le_mul_of_nonneg_right he (bell_pos _ _ ht _).le)⟩

lemma decay_exponent (h : c ∈ Ioo (0:ℝ) 1) : ∃ d : ℝ, 0 < d ∧ 2^d*c = 1 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc := log_neg h.1 h.2
  refine ⟨-log c / log 2,div_pos (neg_pos.mpr hc) hl,?_⟩
  rw [rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ hl.ne',exp_neg,exp_log h.1,
    inv_mul_cancel₀ h.1.ne']

namespace Frame
variable (Q : Frame a)

include Q in
lemma local_upper (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 2*s)
    (hu : Killed s t (potential a) u) (hD : 0 ≤ D)
    (h₀ : ∀ y, |u s y| ≤ D * wide (Lambda a) s y) (x) :
    |u t x| ≤ (2^Lambda a*√(3/2))*D*wide (Lambda a) t x := by
  have hh := signed_upper hu hs hst (Q.rate hs _)
    ⟨(wide_bb _ hs).scale _,fun _ => mul_nonneg hD (bell_pos _ _ hs _).le⟩ h₀ x
  rw [P_scale] at hh
  rw [mul_comm _ D,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (heat_wide Q.lam.le hs hst ht x) hD)

lemma some_decay : ∃ d > 0, Decay Q d := by
  obtain ⟨ξ,hξ,κ,hκ,h⟩ := Q.contract
  obtain ⟨d,hd,hd'⟩ := decay_exponent hκ
  let M := (2^Lambda a*√(3/2))*(Q.A+ξ)
  have ha := Q.a_pos
  have hM : 0 < M := by unfold M; positivity
  have hi (n : ℕ) {s t : ℝ} {u : SpaceTime} (hs : 0 < s) (hst : s ≤ t)
      (he : Killed s t (potential a) u) (hb : t ≤ 2^n*s)
      (D : ℝ) (hD : 0 ≤ D) (h₀ : ∀ y, |u s y| ≤ D*Q.tube ξ s y) :
      near Q t (u t) (M*(2*s/t)^d*D) := by
    induction n generalizing s u D <;> by_cases hle : t ≤ 2*s
    all_goals try
        have ht := hs.trans_le hst
        have hh : 1 ≤ (2*s/t)^d := one_le_rpow (one_le_div ht |>.mpr hle) hd.le
        have h₁ (y) : |u s y| ≤ ((Q.A+ξ)*D) * wide (Lambda a) s y := by
          rw [mul_comm _ D,mul_assoc]
          exact (h₀ _).trans (mul_le_mul_of_nonneg_left (Q.tube_le hs ξ y) hD)
        refine ⟨0,fun x => ?_⟩
        rw [zero_mul,sub_zero]
        have hh' := Q.local_upper hs hst hle he (by positivity) h₁ x
        rw [← mul_assoc _ (Q.A+ξ)] at hh'
        exact hh'.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM.le hh) hD)
          (bell_pos _ _ ht _).le)
    · simp only [pow_zero,one_mul] at hb; linarith
    · rename_i n ih
      have hst' := (not_le.mp hle).le
      obtain ⟨c,hc⟩ := h hs (he.restrict le_rfl hst') D hD h₀
      have hs' : 0 < 2*s := by positivity
      have hv := (he.restrict (by linarith : s ≤ 2*s) le_rfl).sub ((Q.eig hs' hst').scale hs' c)
      obtain ⟨z,hz⟩ := ih hs' hst' hv (by rw [pow_succ,mul_assoc] at hb; exact hb)
        _ (mul_nonneg hκ.1.le hD) hc
      refine ⟨c+z,fun x => ?_⟩
      rw [add_mul,← sub_sub]
      have he' := hz x
      rw [show 2*(2*s)/t = 2*(2*s/t) by ring,mul_rpow (by norm_num)
        (by have := hs.trans_le hst; positivity),
        show M*(2^d*(2*s/t)^d)*(κ*D) = M*(2*s/t)^d*D by
          linear_combination M*(2*s/t)^d*D * hd'] at he'
      exact he'
  refine ⟨d,hd,M*2^d/ξ,by positivity,?_⟩
  intro s t u hs hst he D hD h₀
  have ht := hs.trans_le hst
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/s) (show (1:ℝ) < 2 by norm_num)
  have hh := hi n hs hst he ((div_lt_iff₀ hs).mp hn).le (D/ξ) (by positivity)
    (fun y => (h₀ y).trans (by
      rw [tube,mul_add,← mul_assoc,div_mul_cancel₀ _ hξ.ne']
      exact le_add_of_nonneg_left (mul_pos (div_pos hD hξ) (Q.pos hs _)).le))
  refine hh.mono ht (le_of_eq ?_)
  rw [mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
  ring

end Frame
end StableHeat.Mix
