import checks.CutLawStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement

variable {Ω : Type*} [m : MeasurableSpace Ω]

def c (a : ℝ) := a * (a-1) / Gamma (2-a)
def C (a : ℝ) := c a * ((2-a)⁻¹ + a⁻¹)
def levy (a : ℝ) := (volume.restrict (Ioi (0:ℝ))).withDensity
  (fun z => ENNReal.ofReal (c a * z^(-1-a)))

def jump (a d w z : ℝ) := max (w^(1/a) * z - d) 0

def IsometryFactor : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ d > 0, ∀ w ≥ 0,
    (∫ z, |z*w^(1/a) - jump a d w z|^2 ∂levy a) =
      w * (∫ r, min r d ^ 2 ∂levy a) ∧
    w * (∫ r, min r d ^ 2 ∂levy a) = C a * w * d^(2-a)

abbrev Process (Ω : Type*) := ℝ → Ω → ℝ

def cut (a d : ℝ) (v : Density Ω) (φ : ℝ → ℝ) (t : ℝ) (w : Ω) (p : Mark) :=
  if p.1 ∈ Ioc (0:ℝ) t then φ p.2.1 * jump a d (v p.1.toNNReal w p.2.1) p.2.2 else 0

def full (a : ℝ) (v : Density Ω) (φ : ℝ → ℝ) (t : ℝ) (w : Ω) (p : Mark) :=
  if p.1 ∈ Ioc (0:ℝ) t then φ p.2.1 * (v p.1.toNNReal w p.2.1)^(1/a) * p.2.2 else 0

/-- On the same filtered space, the two compensated integrals up to T. -/
def Pair (a d T : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (v : Density Ω) (φ : ℝ → ℝ) (I J : Process Ω) : Prop :=
  (∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)) ∧
  (∀ᵐ w ∂P, IsCadlag (fun t => J (max t 0) w)) ∧
  ∀ t ∈ Icc 0 T, Integral a P 𝓕 N t.toNNReal (cut a d v φ t) (I t) ∧
    Integral a P 𝓕 N t.toNNReal (full a v φ t) (J t)

def WeakIdentity (P : Measure Ω) (μ : State) (X : Path Ω) (φ : ℝ → ℝ) (I : Process Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ t ≥ 0, (∫ y, φ y ∂(X t.toNNReal w : Measure ℝ)) = (∫ y, φ y ∂(μ : Measure ℝ)) +
    1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)) +
    I t w

def size (φ : ℝ → ℝ) := sSup (range fun x => |φ x|)

def printed (a d T : ℝ) (μ : State) (φ : ℝ → ℝ) :=
  C a * size φ ^ 2 * T * (μ.mass : ℝ) * d^(2-a)

def maximum (T : ℝ) (I J : Process Ω) (w : Ω) :=
  (sSup ((fun t => |I t w - J t w|) '' Icc 0 T)) ^ 2

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.IsometryFactor
#print axioms Manuscript.Replacement.Pair
#print axioms Manuscript.Replacement.WeakIdentity
#print axioms Manuscript.Replacement.printed
#print axioms Manuscript.Replacement.maximum

