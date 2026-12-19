import StableHeat.Dynkin.Variation

/-! The localized, two-solution exponential rule. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ}

def obs (φ ψ : ℝ → ℝ) (μ η : State) := exp (-(eval μ φ + eval η ψ))

lemma obs_bound (hφ : ∀ y, 0 ≤ φ y) (hψ : ∀ y, 0 ≤ ψ y) (μ η) : |obs φ ψ μ η| ≤ 1 := by
  rw [obs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (add_nonneg (eval_nn _ hφ) (eval_nn _ hψ))

def stoppedY (φ ψ : ℝ → ℝ) (X Y : Path Ω) (σ τ : Ω → ℝ) (ω : Ω) (r : ℝ) :=
  obs φ ψ (X (min r (σ ω)) ω) (Y (min r (τ ω)) ω)

theorem local_rule (h : Segment N μ X u T) (k : Segment N η Y v T)
    (hl : Localization P ℱ X σ) (hk : Localization P ℱ Y τ)
    (hx : TestedUntil N X u σ T) (hy : TestedUntil N Y v τ T) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ)
    (hd : Bounded B (halfLap φ)) (he : Bounded B (halfLap ψ)) (n : ℕ) :
    Mesh.Rule P ℱ T ((factor a B+B)*(n+n:ℝ))
      (stoppedY φ ψ X Y (σ n) (τ n)) (stoppedD a φ ψ u v (σ n) (τ n)) := by
  have ha' := zero_lt_one.trans ha.1
  have hv := limited h hl n
  have hw := limited k hk n
  have h₁ := h.predictable
  have h₂ := k.predictable
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hv,hw] with ω hu hv'
    have hi := hu.rate hv' h₁ h₂ ha' hp hq hd he
    refine ⟨fun r hr => ?_,fun _ _ => obs_bound hp.nn hq.nn _ _,hi.1,hi.2⟩
    have hc : Cad (fun r => X r ω) := hu.cad
    have hc' : Cad (fun r => Y r ω) := hv'.cad
    exact ((hc.stopped_right hφ.eval_cont hu.nn hr.1.le).add
      (hc'.stopped_right hψ.eval_cont hv'.nn hr.1.le)).neg.rexp
  · intro r hr
    exact ((h.stopped_meas hl n hφ.eval_cont (eval_meas_nn hp.meas hp.nn) hr.1).add
      (k.stopped_meas hk n hψ.eval_cont (eval_meas_nn hq.meas hq.nn) hr.1)).neg.exp
  · intro s hs t hst ht
    have hi := common_integral (hx.shrink ht) (hy.shrink ht) hφ hψ hp hq hs hst n
    have hj := common_action ha hs hp hq h.nonneg k.nonneg hi
    have hz := hi.exponential trivial (K := factor a B * (n+n:ℝ))
      (by have := hp.nonneg; unfold factor; positivity) (by
        filter_upwards [hv,hw,hj] with ω hu hv' hj'
        rw [hj']
        have hm := hu.energy hv' h₁ h₂ ha' hp hq
        exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans
          ((setIntegral_mono_set hm.1.abs (ae_of_all _ fun _ => abs_nonneg _)
            (ae_of_all _ fun _ hr => Ioc_subset_Ioc hs ht hr)).trans hm.2))
    refine ⟨_,hz,?_⟩
    filter_upwards [hv,hw,hj] with ω hu hv' hj'
    change _ = ∫ r in Ioc s t, stoppedE a φ ψ u v (σ n) (τ n) ω r at hj'
    rw [hu.expand hv' h₁ h₂ ha' hp hq hd he hs ht,hj']
    simp only [stoppedY,obs,← exp_add,bothI,innovation]
    congr 1; ring

end StableHeat.SPDE.Dynkin
