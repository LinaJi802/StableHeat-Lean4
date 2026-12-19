import checks.FluxIntegral

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

def jumpSpeed {Ω : Type*} (X Y : Path Ω) (u u' : Density Ω) (a h C : ℝ)
    (w : (ℝ × ℝ) × Ω) (T : ℝ → ℝ → ℝ) (t : ℝ) :=
  jumpMean a (coefficient h t) (testGap X Y a h w t) (remaining h w t)
    w.1.2 (u (oldTime h w t) w.2) (u' (oldTime h w t) w.2) C T

structure FiniteDrifts {Ω : Type*} (X Y : Path Ω) (u u' : Density Ω) (a h d C : ℝ)
    (w : (ℝ × ℝ) × Ω) (E : ℝ) : Prop where
  old : IntegrableOn (ySpeed X Y u u' a h d w) (Ioc (0:ℝ) E)
  log : IntegrableOn (lSpeed X Y u u' a h C w) (Ioc (0:ℝ) E)
  ratio : IntegrableOn (piSpeed X Y u u' a h C w) (Ioc (0:ℝ) E)
  second : IntegrableOn (jumpSpeed X Y u u' a h C w (fun _ j => j^2)) (Ioc (0:ℝ) E)
  logSecond : IntegrableOn (jumpSpeed X Y u u' a h C w (fun m j => logShift m j ^ 2)) (Ioc (0:ℝ) E)
  correction : IntegrableOn (jumpSpeed X Y u u' a h C w Sampling.correction) (Ioc (0:ℝ) E)

variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {M B K : ℝ}
local notation "D₀" => testGap X Y a h b₀
local notation "r₀" => remaining h b₀
local notation "u₀" => fun t => u (oldTime h b₀ t) (Prod.snd b₀)
local notation "u₁" => fun t => u' (oldTime h b₀ t) (Prod.snd b₀)

theorem Covered.finite {E : ℝ}
    (h₁ : Covered X Y u u' a h b₀ E) (h₂ : Detected X Y u u' a h b₀ E)
    (ha : a ∈ Ioo (1:ℝ) 2) (ht : Tests a d c B C K) :
    FiniteDrifts X Y u u' a h d C b₀ E := by
  have he {T : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry T))
      (hb : ∀ M, ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
        jumpMean a b D r x f g C T ∈ Icc 0 L) :
      IntegrableOn (jumpSpeed X Y u u' a h C b₀ T) (Ioc (0:ℝ) E) := by
    refine h₁.integral h₂ (fun b D r x f g => jumpMean a b D r x f g C T) ?_
      (fun S => S.jump_mean hm C)
    intro M
    obtain ⟨L,hL⟩ := hb M
    refine ⟨L,fun U hv => (abs_of_nonneg (hL U hv).1).le.trans (hL U hv).2⟩
  refine ⟨h₁.integral h₂ (fun b D r x f g => yDrift a b D r x f g (guardTest a d))
    (ht.old_bound ha h) (fun S => S.y_read (guard_data ha ht.guard.le).meas
      (guard_move_bb ha d).meas),
    h₁.integral h₂ (fun b D r x f g => logPiDrift a b D r x f g (spatial a C))
      (ht.spatial.log_bound ha h) (fun S => S.log_speed C),
    h₁.integral h₂ (fun b D r x f g => piDrift a b D r x f g (spatial a C))
      (ht.spatial.pi_bound ha h) (fun S => S.ratio_speed C),
    he (by unfold Function.uncurry; fun_prop) ?_,
    he (by unfold Function.uncurry logShift; fun_prop) ?_,
    he (by unfold Function.uncurry correction logShift; fun_prop) ?_⟩
  all_goals
    intro M
    obtain ⟨L,hL⟩ := ht.spatial.moment_bound ha h M
  · exact ⟨L,fun U hv => (hL U hv).1⟩
  · exact ⟨L,fun U hv => (hL U hv).2.1⟩
  · exact ⟨L,fun U hv => (hL U hv).2.2⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Covered.finite

