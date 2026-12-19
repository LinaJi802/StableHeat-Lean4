import StableHeat.Shooting.Barrier

/-!
# Passing from finite terminal conditions to a trajectory on the half-line
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Real Topology

structure Bounds (u : ℝ → ℝ) (K M : ℝ) : Prop where
  nonneg : ∀ x ≥ 0, 0 ≤ u x
  upper : ∀ x ≥ 0, u x ≤ x+K
  slope : ∀ c : ℝ, 0 < c → c < 1 → ∀ x ≥ 0, 2*M+c < c*(1-c)*x^2 → u x ≤ c*x

theorem select {u q : ℝ → ℝ → ℝ} {K M L : ℝ} (hl : 0 ≤ L)
    (r : ∀ v ∈ Icc (0:ℝ) L, Riccati (u v) (q v) K)
    (co : ∀ t ≥ 0, Continuous (fun v => u v t))
    (anti : ∀ v ∈ Icc (0:ℝ) L, AntitoneOn (q v) (Ici 0))
    (source : ∀ v ∈ Icc (0:ℝ) L, ∀ t ≥ 0, -M ≤ q v t ∧ 2*q v t ≤ 1 + K^2)
    (ends : ∀ t ≥ 0, (u 0 t ≤ 0 ∧ 0 ≤ u L t) ∨ (u L t ≤ 0 ∧ 0 ≤ u 0 t)) :
    ∃ v ∈ Icc (0:ℝ) L, Bounds (u v) K M := by
  have finite (n : ℕ) : ∃ v ∈ Icc (0:ℝ) L, u v n = 0 := by
    rcases ends n (Nat.cast_nonneg n) with h | h
    · exact intermediate_value_Icc hl (co n (Nat.cast_nonneg n)).continuousOn h
    · exact intermediate_value_Icc' hl (co n (Nat.cast_nonneg n)).continuousOn h
  choose v hv hi using finite
  obtain ⟨v₀,h₀,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hv
  have tend (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n => u (v (φ n)) x) atTop (𝓝 (u v₀ x)) :=
    (co x hx).continuousAt.tendsto.comp ht
  have tend' : Tendsto (fun n => (φ n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hu (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :=
    (r (v n) (hv n)).upper (fun s hs => (source (v n) (hv n) s hs).2) hx
  have hlo (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) n) :=
    (r (v n) (hv n)).terminal (anti _ (hv n)) (hi n) hx
  refine ⟨v₀,h₀,?_,?_,?_⟩
  · intro x hx
    apply ge_of_tendsto (tend x hx)
    filter_upwards [tend'.eventually (eventually_ge_atTop x)] with n hn
    exact hlo _ ⟨hx,hn⟩
  · exact fun x hx => (r v₀ h₀).upper (fun s hs => (source _ h₀ s hs).2) hx
  · intro c hc hc' x hx hm
    apply le_of_tendsto (tend x hx)
    filter_upwards [tend'.eventually (eventually_ge_atTop x)] with n hn
    refine small_slope hc hc' hx hn hm (u := u (v (φ n))) (q := q (v (φ n))) ?_ ?_ ?_
    · rw [hi]
      positivity
    · exact fun t ht => (r _ (hv _)).actual (hx.trans ht.1)
        (hlo _ ⟨hx.trans ht.1,ht.2⟩) (hu _ (hx.trans ht.1))
    · exact fun t ht => (source _ (hv _) t (hx.trans ht.1)).1

namespace Problem
variable (P : Problem)

def source (b r v t : ℝ) := clip P.C (P.W b r v t) + P.V t - clip P.C r

lemma riccati (b r v : ℝ) : Riccati (P.U b r v) (P.source b r v) P.K :=
  ⟨P.k0,P.initial_U _ _ _, fun _ ht => P.dU _ _ _ ht⟩

lemma continuous_at_time {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    Continuous (fun z => P.regular.flow z t i) :=
  (continuous_apply i).comp (P.regular.continuous_init t ht)

lemma continuous_all {t : ℝ} (ht : 0 ≤ t) {X : Type*} [TopologicalSpace X]
    {b r v : X → ℝ} (hb : Continuous b) (hr : Continuous r) (hv : Continuous v)
    (i : Fin 4) : Continuous (fun x => P.Y (b x) (r x) (v x) t i) := by
  apply (P.continuous_at_time ht i).comp (f := fun x => initial (b x) (r x) (v x))
  apply continuous_pi
  intro j
  fin_cases j <;> simp [initial] <;> fun_prop

lemma w_nonneg {b r v : ℝ} (hv : 0 ≤ v) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.W b r v t := by
  refine no_negative ht (fun x hx => P.dW b r v hx) (by simpa) ?_
  intro x hx hn
  rw [clip_zero hn.le]
  simp

lemma w_anti {b r v : ℝ} (h : P.K = 0 ∨ b = 0) : AntitoneOn (P.W b r v) (Ici 0) := by
  intro x hx y hy he
  have hx0 : 0 ≤ x := hx
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv (f := fun t => -P.W b r v t) he
    (fun t ht => (P.dW b r v (hx0.trans ht.1)).neg.continuousAt.continuousWithinAt) ?_
  intro t ht
  refine ⟨_,(P.dW b r v (hx0.trans ht.1.le)).neg,neg_nonneg.mpr ?_⟩
  rcases h with h | h
  · rw [h,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (clip_nonneg _ _)
        (sub_nonpos.mpr (clip_le (hx0.trans ht.1.le) _))) (clip_nonneg _ _)
  · simp [h,clip_zero le_rfl]

lemma w_le {b r v : ℝ} (h : P.K = 0 ∨ b = 0) {t : ℝ} (ht : 0 ≤ t) : P.W b r v t ≤ v := by
  simpa using P.w_anti (r := r) (v := v) h (self_mem_Ici) ht ht

lemma w_zero {b r : ℝ} (h : P.K = 0 ∨ b = 0) {t : ℝ} (ht : 0 ≤ t) : P.W b r 0 t = 0 :=
  (P.w_le h ht).antisymm (P.w_nonneg le_rfl ht)

end Problem
end StableHeat.Shooting
