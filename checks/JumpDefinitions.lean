import checks.GeometricStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/- The two coefficients, the signed direction, the convex function and
the mark integral for Lemma 2.10. -/
namespace Remainders

def width (δ L A : ℝ) := δ*A/(L*δ+A)
def slope (δ L A : ℝ) := δ*(L*δ)/(L*δ+A)^2
def radius (D b : ℝ) := √(D^2+b^2)
def convex (δ L D A : ℝ) := radius D (width δ L A) - width δ L A

def gap (δ L D A z w : ℝ) :=
  let b := width δ L A
  let r := radius D b
  convex δ L z w - convex δ L D A -
    (D/r*(z-D) + (b/r-1) * slope δ L A * (w-A))

def signed (a u v : ℝ) := u^(1/a) - v^(1/a)
def direction (s : ℝ) := if s < 0 then (-1:ℝ) else 1
def reach (b D s : ℝ) := b + max (direction s * D) 0

def coefficient (a δ L D A u v : ℝ) :=
  let b := width δ L A
  let s := signed a u v
  |s|^a * (b^2 / reach b D s ^ (1+a))

def weighted (h x : ℝ) (f : ℝ → ℝ) := ∫ y, f y * heat h (x-y)
def total (h x : ℝ) (f g : ℝ → ℝ) := weighted h x f + weighted h x g
def diff (h x : ℝ) (f g : ℝ → ℝ) := weighted h x f - weighted h x g

def mainTerm (a δ L h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  heat h (x-y) ^ a * coefficient a δ L (diff h x f g) (total h x f g) (f y) (g y)

def scalar (a δ L h x : ℝ) (f g : ℝ → ℝ) :=
  if total h x f g = 0 then 0 else ∫ y, mainTerm a δ L h x f g y

def markTerm (a δ L h x : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  let D := diff h x f g
  let A := total h x f g
  let P := heat h (x-p.1)
  gap δ L D A (D + P * signed a (f p.1) (g p.1) * p.2)
    (A + P * (f p.1^(1/a) + g p.1^(1/a)) * p.2)

def compensator (a δ L h x : ℝ) (f g : ℝ → ℝ) :=
  if total h x f g = 0 then 0 else
    ∫ p, markTerm a δ L h x f g p ∂(volume : Measure ℝ).prod (levy a)

def Slice (f : ℝ → ℝ) := Measurable f ∧ (∀ z, 0 ≤ f z) ∧ Integrable f

def atSite {Ω : Type*} (u₀ v : Density Ω)
    (H : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (w : Site Ω) :=
  H w.1 (u₀ w.2.1.toNNReal w.2.2) (v w.2.1.toNNReal w.2.2)

def bracket {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : ℝ)
    (u₀ v : Density Ω) (H : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :=
  ∫ w, atSite u₀ v H w ∂averageMeasure P τ T

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.coefficient
#print axioms Manuscript.Remainders.compensator
#print axioms Manuscript.Remainders.bracket

