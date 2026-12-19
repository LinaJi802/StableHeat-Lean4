import StableHeat.Linear.Envelope

/-! Checking the barrier and applying the classical maximum principle. -/
noncomputable section
namespace StableHeat.Linear
open Real Set Heat Shooting Heat.ClassicalHeat
variable {V : ℝ → ℝ} {a c l d B K D C t r : ℝ}

private lemma algebra {A H E J z w k u : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hH : 0 ≤ H) (hE : 0 ≤ E) (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hgap : w/t-k ≤ B*(u/t)) (hC : C*r = B+K)
    (hdom : (l+1/2+r-d-β d*z^2)*E ≤ K*H) :
    -(k*(A*H+A*u*E)) ≤
      A*(-(l+1/2)/t+C*r*(u/t))*H - A/(2*t)*(z*J + (2*(w-(l+1/2))*H-z*J)) +
      (A*u*((-(l+1/2)-r)/t+C*r*(u/t))*E -
        A*u/(2*t)*(z*(2*(-d)*z*E)+(4*d^2*z^2-2*d)*E)) := by
  have h₁ : K*(u/t) ≤ C*r*(u/t)+k-w/t := by rw [hC]; linarith only [hgap]
  have h₂ : 0 ≤ C*r*(u/t)+k :=
    (mul_nonneg hK (div_nonneg hu ht.le)).trans (h₁.trans
      (sub_le_self _ (div_nonneg hw ht.le)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA hH)
  have h₄ := mul_nonneg (mul_nonneg (mul_nonneg hA hu) hE) h₂
  have h₅ := mul_le_mul_of_nonneg_left hdom (div_nonneg (mul_nonneg hA hu) ht.le)
  unfold β at h₅
  linear_combination h₃ + h₄ + h₅

lemma super (G : Ground V l) (he : Function.Even V) (hn : ∀ x, 0 ≤ V x)
    (ht : 0 < t) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hC : C*r = B+K) (hdom : ∀ z, (l+1/2+r-d-β d*z^2)*E d z ≤ K*G.H z)
    (x k : ℝ) (hgap : V (x/√t)/t-k ≤ B*t^(-r-1)) :
    -(k*envelope G D C r d t x) ≤ (classical G he D C r d).residual t x := by
  have h₀ : 0 ≤ A D (-(l+1/2)) C r t := by unfold A; positivity
  have heq := splitA ht D C (l+1/2) r
  unfold A at heq
  rw [rpow_sub ht,rpow_one] at hgap
  let m := profile (boosted_amplitude D (-(l+1/2)) C r) G.dH (G.ddH he)
  let n := profile (boosted_amplitude D (-(l+1/2)-r) C r) (dE d) (ddE d)
  change _ ≤ (m.add n).residual t x
  rw [residual_add]
  simp only [m,n,profile_residual,envelope]
  simp only [A,heq,show t^(-r-1) = t^(-r) / t by rw [rpow_sub ht,rpow_one]]
  exact algebra (J := G.Hd (x/√t)) (E := E d (x/√t)) ht h₀ (G.H_pos _).le (exp_pos _).le (rpow_nonneg ht.le _)
    hK (hn _) hgap hC (hdom _)

theorem normalized (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hd : 0 < d) (hd' : d < 1/2) :
    ∃ M > 0, ∀ L ≥ c, ∀ D ≥ 0, ∀ u : SpaceTime, ∀ h : ClassicalHeat 1 u,
      UpperOnStrips 1 u → (∀ x, u 1 x ≤ D*E d x) →
      (∀ t > 1, ∀ x, h.residual t x ≤ -(kill a L t x*u t x)) →
      ∀ t ≥ 1, ∀ x, u t x ≤ M*D*t^(-(Lambda a+1/2)) := by
  obtain ⟨G⟩ := Lambda_ground ha
  have he : Function.Even (W a) := by
    rw [W_eq ha]
    exact (canonical a ha).W_even (canonical_even ha)
  have hn (x) : 0 ≤ W a x := by rw [W_eq ha]; exact ((canonical a ha).W_pos x).le
  obtain ⟨r,hr,B,hB,hb⟩ := kill_error ha hc
  obtain ⟨K,hK,hk⟩ := tail_absorb G hd hd' r
  let C := (B+K)/r
  obtain ⟨M,hM,hm⟩ := bounded G hr hd (show 0 < C by unfold C; positivity)
  refine ⟨M,hM,fun L hL D hD u h hu h₀ h₁ t ht x => le_trans ?_ (hm D hD t ht x)⟩
  apply h.compare (classical G he D C r d) hu (fun _ hs => nonneg G (zero_lt_one.trans_le hs) hD
    C r d) (fun y => (h₀ y).trans (initial G hD C r d y))
    (fun _ hs => kill_nn ha (hc.le.trans hL) (zero_lt_one.trans hs)) h₁ _ ht x
  exact fun s hs y => super G he hn (zero_lt_one.trans hs) hD hK.le (div_mul_cancel₀ _ hr.ne')
    hk y _ (hb L hL s (zero_lt_one.trans hs) y)

end StableHeat.Linear
