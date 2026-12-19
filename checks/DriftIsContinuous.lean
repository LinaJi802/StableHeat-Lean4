import checks.FiniteExceptionalTimes

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

theorem primitive_paced (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hw : Good a d μ w) (hf : Mask f L) (T : ℝ) :
    ∃ R, Paced T R (fun t => primitive a d μ f t w) ∅ := by
  let c := L*(mass μ + hw.deposit T)
  have hc : 0 ≤ c := mul_nonneg hf.pos (add_nonneg (mass_nn _) (hw.deposit_nn T))
  refine ⟨_,paced_lipschitz (C := 1/2*c) (by positivity) ?_⟩
  intro s t hs ht hT
  have hap := zero_lt_one.trans ha.1
  rw [primitive_diff hap hd.le hw hf hs ht,drift,abs_mul,
    abs_of_pos (show (0:ℝ)<1/2 by norm_num),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine abs_integral_le_integral_abs.trans (le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const c) ?_) (le_of_eq ?_))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (bound_eval _ hf.curvature).trans (mul_le_mul_of_nonneg_left
      (hw.mass_bound hap hd.le (kill_pos ha hd).le (hs.trans hr.1.le) (hr.2.trans hT)) hf.pos)
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc_of_le ht,mul_comm]

def testedNoise (a d : ℝ) (u : States) (f : ℝ → ℝ) (t : ℝ) (w : World) :=
  innovationAt a d u.1 f t w - innovationAt a d u.2 f t w

def testedDrift (a d : ℝ) (u : States) (f : ℝ → ℝ) (t : ℝ) (w : World) :=
  primitive a d u.1 f t w - primitive a d u.2 f t w

theorem tested_martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u) (hf : Mask f L) :
    Martingale (fun t : ℝ≥0 => testedNoise a d u f t) (HalfLine.shorten (flow a)) (base a) :=
  (innovation_martingale ha hd u.1 hf).sub (innovation_martingale ha hd u.2 hf)

lemma track_components (a d u f w t) :
    track a d u f w t = track a d u f w 0 + testedDrift a d u f t w + testedNoise a d u f t w := by
  unfold track tested difference testedDrift testedNoise innovationAt Joint.output primitive
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.primitive_paced
#print axioms StableHeat.Cut.Concentration.tested_martingale
#print axioms StableHeat.Cut.Concentration.track_components

