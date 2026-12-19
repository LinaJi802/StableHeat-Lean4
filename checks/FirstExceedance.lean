import checks.StoppedRatioLemma
import checks.MassExitLemma

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable {D : ℝ → Ω → ℝ} {w : Ω}
open Manuscript.Details

def crosses (D : ℝ → Ω → ℝ) (b : ℝ) (w : Ω) : Set (WithTop ℝ) :=
  {z | ∃ t : ℝ, z = ↑t ∧ t ∈ Icc (0:ℝ) 1 ∧ b < D t w}

def first (D : ℝ → Ω → ℝ) (b : ℝ) (w : Ω) := sInf (crosses D b w)
def clipped (D : ℝ → Ω → ℝ) (b : ℝ) (w : Ω) :=
  (min (first D b w) (↑(1:ℝ) : WithTop ℝ)).untopA

omit m in
lemma lower (D : ℝ → Ω → ℝ) (b : ℝ) (w : Ω) :
    (↑(0:ℝ) : WithTop ℝ) ∈ lowerBounds (crosses D b w) := by
  rintro _ ⟨t,rfl,ht,_⟩
  exact WithTop.coe_le_coe.mpr ht.1

omit m in
lemma first_lt :
    first D b w < ↑r ↔ ∃ t ∈ Icc (0:ℝ) 1, t < r ∧ b < D t w := by
  rw [first,inf_strict (show BddBelow (crosses D b w) from ⟨_,lower ..⟩)]
  constructor
  · rintro ⟨_,⟨t,rfl,ht,h⟩,hr⟩
    exact ⟨t,ht,WithTop.coe_lt_coe.mp hr,h⟩
  rintro ⟨t,ht,hr,h⟩
  exact ⟨_,⟨t,rfl,ht,h⟩,WithTop.coe_lt_coe.mpr hr⟩

omit m in
lemma first_le (ht : t ∈ Icc (0:ℝ) 1) (h : b < D t w) : first D b w ≤ ↑t :=
  csInf_le ⟨_,lower ..⟩ ⟨t,rfl,ht,h⟩

omit m in
lemma first_by_one :
    first D b w ≤ ↑(1:ℝ) ↔ ∃ t ∈ Icc (0:ℝ) 1, b < D t w := by
  constructor
  · intro h
    obtain ⟨t,ht,_,he⟩ := first_lt.mp (h.trans_lt (WithTop.coe_lt_coe.mpr one_lt_two))
    exact ⟨t,ht,he⟩
  rintro ⟨t,ht,h⟩
  exact (first_le ht h).trans (WithTop.coe_le_coe.mpr ht.2)

omit m in
lemma clipped_val (D : ℝ → Ω → ℝ) (b) (w : Ω) :
    (↑(clipped D b w) : WithTop ℝ) = min (first D b w) ↑(1:ℝ) := by
  have hn : min (first D b w) ↑(1:ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..)
  unfold clipped
  generalize min (first D b w) ↑(1:ℝ) = q at *
  lift q to ℝ using hn
  rfl

omit m in
lemma clipped_mem (D : ℝ → Ω → ℝ) (b) (w : Ω) : clipped D b w ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [← WithTop.coe_le_coe,clipped_val]
    exact le_min (inf_lower fun _ h => lower D b w h) (WithTop.coe_le_coe.mpr zero_le_one)
  rw [← WithTop.coe_le_coe,clipped_val]
  exact min_le_right ..

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.first_lt
#print axioms StableHeat.Growth.SourceStop.first_by_one
#print axioms StableHeat.Growth.SourceStop.clipped_val
#print axioms StableHeat.Growth.SourceStop.clipped_mem

