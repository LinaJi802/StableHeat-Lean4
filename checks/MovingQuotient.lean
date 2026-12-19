import checks.EndpointTests

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The endpoint gain from (4.14) and the time-dependent Laplace
quotient H, evaluated on the path of the lower solution. -/

theorem quotient_floor (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hb : exp 1 < b)
    (hw : WeightBounds a δ C D) (hr : 0 < r) (h₀ : 0 ≤ d)
    (hy : eval μ (zoom a r x (guardTest a d)) ≤ R) :
    exp (-(D*R)) ≤ quotientValue a b δ (period δ b) r x μ := by
  have hp := (exp_pos _).trans hb
  have hV : 0 ≤ eval μ (infiniteTest a r x) := integral_nonneg (infinite_data ha hr x).nn
  have hi := (zoom_data (enlarged_data ha hp hd (period δ b)) hr a x).integrable
    (μ := (μ : Measure ℝ))
  have hj := (zoom_data (guard_data ha h₀) hr a x).integrable (μ := (μ : Measure ℝ))
  have hu : eval μ (moving a b δ (period δ b) r x) ≤ D*eval μ (zoom a r x (guardTest a d)) := by
    rw [← eval_scale]
    refine integral_mono hi (hj.const_mul _) (fun y => ?_)
    exact (mul_le_mul_of_nonneg_left (hw.entry b hb d h₀ (coord r x y))
      (rpow_nonneg hr.le (-p a))).trans_eq (by unfold zoom; ring)
  rw [quotientValue,exp_le_exp,neg_le_neg_iff]
  exact (sub_le_self _ hV).trans (hu.trans (mul_le_mul_of_nonneg_left hy hw.roof.le))

variable {Ω : Type*}

def laplaceValue (Y : Path Ω) (a b δ h : ℝ) (w : (ℝ × ℝ) × Ω) (u v : ℝ) :=
  quotientValue a b δ (u-v) (remaining h w v) w.1.2 (Y (oldTime h w v) w.2)

def laplaceSpeed (X Y : Path Ω) (U V : Density Ω) (a b δ h : ℝ)
    (w : (ℝ × ℝ) × Ω) (u v : ℝ) :=
  let r := remaining h w v
  let s := oldTime h w v
  hDrift a (8/9) (testGap X Y a h w v) r (infiniteTest a r w.1.2)
    (moving a b δ (u-v) r w.1.2) (U s w.2) (V s w.2)

def amount (Y : Path Ω) (a h δ : ℝ) (w : (ℝ × ℝ) × Ω) (u : ℝ) :=
  zoomRead Y a h (broad δ) w u

def terminalValue (Y : Path Ω) (a b δ h : ℝ) (w : (ℝ × ℝ) × Ω) (u : ℝ) :=
  exp (-(b * amount Y a h δ w u))

def observed (X Y : Path Ω) (U V : Density Ω) (a z h d C b δ : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) : Windows ((ℝ × ℝ) × Ω) where
  T := finish X Y U V a z h Z
  B := cutHeight X Y a h
  Y := yValue Y a h d
  logPi := lValue X Y a h C
  J := jValue X Y U V a h
  H := laplaceValue Y a b δ h
  g := laplaceSpeed X Y U V a b δ h
  terminal := terminalValue Y a b δ h

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.quotient_floor

