import StableHeat.Wake.Broaden

/-! Pass to the time scale where the smoothed datum fits the spectral bound. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


lemma Pilot.smooth (U : Pilot a C n) (hr : Radius a R) (hh : 0 < h) (x) :
    expansion a n h (R*h) x ≤
      Mix.stretch a R * pad a * exp (ρ a (Lambda a)/2*tick n) * h^ρ a (Lambda a) *
        wide (Lambda a) (R*h) x := by
  have hp := hr.pos
  have hv := pad_pos a
  have hw := mul_pos hp hh
  have hs : 2*h ≤ R*h := mul_le_mul_of_nonneg_right hr.two hh.le
  have hd : Data (expansion a n h (2*h)) := (terminal_data U.ha n hh 0).sol U.ha _
  rw [expand_step U.ha n hh (by linarith : h ≤ 2*h) hs]
  have hc : 0 ≤ pad a * exp (ρ a (Lambda a)/2*tick n)*h^(-p a) := by positivity
  have he := via_halo U.ha hd hw hc (U.soften hr hh) (sub_nonneg.mpr hs) x
  apply (he.trans (mul_le_mul_of_nonneg_left (halo_mono
    (add_pos_of_pos_of_nonneg hw (by linarith)) (show R*h+2*(R*h-2*h) ≤ 3*(R*h) by linarith) x) hc)).trans
  rw [wide,bell,halo,div_pow,sq_sqrt hw.le,show -(1/3)*(x^2/(R*h)) = -(x^2/(3*(R*h))) by ring,
    stretch_eq a hp hh]
  exact le_of_eq (by ring)

def decay (a n : ℝ) := exp (-(ρ a (Lambda a)/4)*tick n)
lemma decay_pos (a n) : 0 < decay a n := exp_pos _

structure Reach (M : Model a) (R n : ℝ) : Prop where
  radius : Radius a R
  step : R ≤ exp (tick n)
  fee : M.pay*Mix.stretch a R*pad a ≤ exp (ρ a (Lambda a)/4*tick n)

lemma reaches (M : Model a) (hr : Radius a R) : ∀ᶠ n in atTop, Reach M R n := by
  have hd := rho_pos M.ha
  filter_upwards [tick_eventually R,exp_eventually
    (by positivity : 0 < ρ a (Lambda a)/4/1000000) (M.pay*Mix.stretch a R*pad a)] with n h₁ h₂
  exact ⟨hr,h₁,by rw [tick,show ρ a (Lambda a)/4*(n/1000000) =
    ρ a (Lambda a)/4/1000000*n by ring]; exact h₂⟩

variable {M₁ : Model a}
lemma Reach.fee_bound (U : Reach M₁ R n) (hh : 0 < h) (ht : h*exp (tick n) ≤ t) :
    M₁.pay * (Mix.stretch a R * pad a * exp (ρ a (Lambda a)/2*tick n) * h^ρ a (Lambda a)) ≤
      decay a n * t^ρ a (Lambda a) := by
  have hr := rho_pos M₁.ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) ht hr.le) (decay_pos _ _).le)
  rw [mul_rpow hh.le (exp_pos _).le,← exp_mul,decay]
  have he := mul_le_mul_of_nonneg_right U.fee
    (show 0 ≤ exp (ρ a (Lambda a)/2*tick n) * h^ρ a (Lambda a) by positivity)
  rw [← mul_assoc (exp _) (exp _),← exp_add,
    show ρ a (Lambda a)/4*tick n + ρ a (Lambda a)/2*tick n =
      -(ρ a (Lambda a)/4)*tick n + tick n*ρ a (Lambda a) by ring,exp_add] at he
  linarith only [he]

lemma Pilot.depart (U : Pilot a C n) (hr : Reach M₁ R n) (hh : 0 < h)
    (ht : h*exp (tick n) ≤ t) (x) :
    departure a n h t x ≤ decay a n * t^(-p a)*exp (-(1/3)*(x/√t)^2) := by
  have hp := hr.radius.pos
  have hs : h < R*h := by nlinarith [hr.radius.two]
  have hm : R*h ≤ t :=
    (mul_le_mul_of_nonneg_right hr.step hh.le).trans ((mul_comm _ _).trans_le ht)
  have ht' := (hh.trans hs).trans_le hm
  have hc := pad_pos a
  have hv := stretch_pos a hp
  have hu := depart_prop M₁ n hh hs hm
    (by positivity : 0 ≤ Mix.stretch a R * pad a * exp (ρ a (Lambda a)/2*tick n) * h^ρ a (Lambda a))
    (U.smooth hr.radius hh) x
  apply (hu.trans (mul_le_mul_of_nonneg_right (hr.fee_bound hh ht)
    (bell_pos _ _ ht' _).le)).trans
  rw [wide,bell,Mix.amp,← mul_assoc,mul_assoc (decay a n),← rpow_add ht',
    show ρ a (Lambda a)+ -(Lambda a+1/2) = -p a by unfold ρ; ring]

end StableHeat.Growth
