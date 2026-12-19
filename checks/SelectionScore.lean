import checks.CutLawStatement
import checks.OrderedStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open Scales

structure Levels where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  C₀ : ℝ
  p₁ : 0 < c₁
  p₂ : 0 < c₂
  p₃ : 0 < c₃
  p₀ : 0 < C₀

abbrev Readings := ℝ × ℝ × (ℕ → ℝ)

def least (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) (f 0) (fun i acc => min acc (f (i+1))) n

def taper (H : Levels) (η : ℝ) (J : ℕ) (z : Readings) :=
  max 0 (min 1 (min (min ((z.1-H.c₁/2)/(H.c₁/2)) ((2*H.c₂-z.1)/H.c₂))
    (min ((2*H.c₃-z.2.1)/H.c₃) (least J fun i => η*i+H.C₀+1-z.2.2 i))))

def reading (a L : ℝ) (J : ℕ) (x : ℝ) (ν : State) (v : ℝ) : Readings :=
  (grid J ^ (-gamma a)*v,total ν,fun i => prefixSum a L x ν i)

open Classical in
def grade (a η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (x : ℝ) (ν : State) (v : ℝ) :=
  if ν ∈ D then taper H η J (reading a L J x ν v) else 0

/-- A single construction, with the same noise for every initial state. -/
def Regular (a : ℝ) (F : Cutoff.Construction) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N →
    ∀ d > 0, ∀ μ, Cutoff.Equation a d P 𝓕 N μ (F.process N μ d) (F.field N μ d) ∧
      (∀ ν : State, (μ : Measure ℝ) ≤ ν → ∀ᵐ w ∂P, ∀ t,
        (F.process N μ d t w : Measure ℝ) ≤ F.process N ν d t w)

/-- The score uses the genuine left limit of the measure, even at an arrival. -/
def before (F : Cutoff.Construction) (d : ℝ) (μ : State) (n : Measure Mark) (t : ℝ) :=
  leftLim (fun r => F.state d μ n (max r 0)) t

def score (F : Cutoff.Construction) (a η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (d : ℝ) (μ : State) (n : Measure Mark) (t x : ℝ) :=
  grade a η L H J D x (before F d μ n t) (F.density d μ n t x)

def scoreSpec (H : Levels) (η : ℝ) (J : ℕ) : Prop :=
  Continuous (taper H η J) ∧ (∀ z, taper H η J z ∈ Icc (0:ℝ) 1) ∧
  (∀ z : Readings, z.1 ∈ Icc H.c₁ H.c₂ → z.2.1 ≤ H.c₃ →
    (∀ i ≤ J, z.2.2 i ≤ η*i + H.C₀) → taper H η J z = 1) ∧
  ∀ z : Readings, 0 < taper H η J z →
    z.1 ∈ Icc (H.c₁/2) (2*H.c₂) ∧ z.2.1 ≤ 2*H.c₃ ∧ ∀ i ≤ J, z.2.2 i ≤ η*i + H.C₀ + 1

end Marks

end Manuscript

#print axioms Manuscript.Marks.taper
#print axioms Manuscript.Marks.Regular
#print axioms Manuscript.Marks.score
#print axioms Manuscript.Marks.scoreSpec

