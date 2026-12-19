import checks.LocalBalance

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The actual processes used in Step 3 of Lemma 4.1. The two
tests, their damping constants and their bounds depend only on α. -/
variable {B K : ℝ}
structure Tests (a d c B C K : ℝ) : Prop where
  guard : 0 < d
  damping : 0 < c
  cost : 0 ≤ B
  spatial : Confining a C K
  decay : ∀ {f g : ℝ → ℝ} {r x b D : ℝ}, Scene f g → 0 < r → b ≤ 1 →
    D = spread (infiniteTest a r x) f g → 0 < D →
    yDrift a b D r x f g (guardTest a d) ≤ B - c*bar a r x g (guardTest a d)

theorem choose_tests (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∃ d c B C K, Tests a d c B C K := by
  obtain ⟨d,hd,c,hc,B,hB,he⟩ := y_damping ha hp
  obtain ⟨C,K,hC⟩ := confining ha
  exact ⟨d,c,B,C,K,hd,hc,hB,hC,he⟩

lemma Tests.logCost (H : Tests a d c B C K) (ha : a ∈ Ioo (1:ℝ) 2) :
    0 < K + ratioConstant a := add_pos H.spatial.constant (ratioConstant_pos ha)

variable {Ω : Type*}

def remaining (h : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) := b.1.1+h-oldTime h b t
def coefficient (h t : ℝ) := if t ≤ ell h/2 then (1:ℝ) else 8/9

lemma coefficient_range (h t) : coefficient h t ∈ Icc (0:ℝ) 1 := by
  unfold coefficient
  split <;> constructor <;> norm_num

def yValue (Y : Path Ω) (a h d : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  eval (Y (oldTime h b t) b.2) (zoom a (remaining h b t) b.1.2 (guardTest a d))

def lValue (X Y : Path Ω) (a h C : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  log (piValue X Y a h (spatial a C) b t)

def jValue (X Y : Path Ω) (u u' : Density Ω) (a h : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  let r := remaining h b t
  let s := oldTime h b t
  J a (testGap X Y a h b t) r (infiniteTest a r b.1.2) (u s b.2) (u' s b.2)

def ySpeed (X Y : Path Ω) (u u' : Density Ω) (a h d : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  let s := oldTime h b t
  yDrift a (coefficient h t) (testGap X Y a h b t) (remaining h b t)
    b.1.2 (u s b.2) (u' s b.2) (guardTest a d)

def lSpeed (X Y : Path Ω) (u u' : Density Ω) (a h C : ℝ) (b : (ℝ × ℝ) × Ω) (t : ℝ) :=
  let s := oldTime h b t
  logPiDrift a (coefficient h t) (testGap X Y a h b t) (remaining h b t)
    b.1.2 (u s b.2) (u' s b.2) (spatial a C)

def finish (X Y : Path Ω) (u u' : Density Ω) (a z h : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) (b : (ℝ × ℝ) × Ω) :=
  (record X Y u u' a z h Z b).stop (ell h)

def workRate (X Y : Path Ω) (u u' : Density Ω) (a h d C : ℝ) (b : (ℝ × ℝ) × Ω) :=
  occupation (yValue Y a h d b) (lValue X Y a h C b) (jValue X Y u u' a h b)

def costTime (X Y : Path Ω) (u u' : Density Ω) (a z h d C : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) (b : (ℝ × ℝ) × Ω) :=
  acc (ell h) (finish X Y u u' a z h Z b) (workRate X Y u u' a h d C b)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.choose_tests
#print axioms StableHeat.Growth.Sampling.Tests.logCost
#print axioms StableHeat.Growth.Sampling.coefficient_range

