import checks.EscapingPotential

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

def logDefect (a ε : ℝ) (g : ℝ → ℝ) (l z : ℝ) :=
  |Wg a ε g (exp l) z - StableHeat.W a z|

def maxDeviation (a ε : ℝ) (g : ℝ → ℝ) (l : ℝ) :=
  ⨆ z, logDefect a ε g l z

def totalDeviation (a ε : ℝ) (g : ℝ → ℝ) (s t : ℝ) :=
  ∫ l in log s..log t, maxDeviation a ε g l

lemma continuous_deviation (M : Model a) (he : 0 < ε) (hg : Data g) :
    Continuous (Function.uncurry (logDefect a ε g)) := by
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos _ he).le,hg⟩
  refine continuous_iff_continuousAt.mpr fun ⟨l,z⟩ => ?_
  have ht : ContinuousAt (fun p : ℝ × ℝ => exp p.1) (l,z) := by fun_prop
  have hY := (H.Y_cont (exp_pos l) (√(exp l)*z)).comp
    (f := fun p : ℝ × ℝ => (exp p.1,√(exp p.1)*p.2))
    (x := (l,z)) (by fun_prop)
  exact ((ht.mul (continuousAt_const.mul (hY.rpow_const
    (.inr (sub_nonneg.mpr M.ha.1.le))))).sub
      (M.W_bd.continuous.continuousAt.comp continuousAt_snd)).abs

lemma deviation_escape (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε)
    (hg : Data g) (hc : AtInfinity g) (r) :
    Tendsto (Function.uncurry (logDefect a ε g)) (spatialTail r) (𝓝 0) := by
  have hx : Tendsto (fun p : ℝ × ℝ => |p.2|) (spatialTail r) atTop :=
    (tendsto_comap (f := fun x : ℝ => |x|)).comp tendsto_snd
  have ht : Tendsto (fun p : ℝ × ℝ => exp p.1) (spatialTail r) (𝓝 (exp r)) :=
    tendsto_fst.rexp
  simpa only [Function.uncurry,logDefect,sub_zero,abs_zero] using!
    ((Wg_escape ha he hg hc hx ht (exp_pos r)).sub (W_escape ha hx)).abs

theorem continuous_deviation_norm (M : Model a) (he : 0 < ε)
    (hg : Data g) (hc : AtInfinity g) : Continuous (maxDeviation a ε g) :=
  continuous_supremum (continuous_deviation M he hg) (fun _ _ => abs_nonneg _)
    (deviation_escape M.ha he hg hc)

end StableHeat.Mix

#print axioms StableHeat.Mix.continuous_deviation
#print axioms StableHeat.Mix.deviation_escape
#print axioms StableHeat.Mix.continuous_deviation_norm
