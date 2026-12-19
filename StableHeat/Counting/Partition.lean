import StableHeat.Counting.Patch

/-! Multiplication by one Laplace coordinate can be written with disjoint cells by refining the finite partition. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

def divide (C : ι → Set Mark) (B : Set Mark) : Option (ι ⊕ ι) → Set Mark
  | none => B \ (⋃ i, C i)
  | some (.inl i) => C i ∩ B
  | some (.inr i) => C i \ B

def powers (r : ι → ℕ) : Option (ι ⊕ ι) → ℕ
  | none => 1
  | some (.inl i) => r i + 1
  | some (.inr i) => r i

lemma divide_disjoint {C : ι → Set Mark} (hd : Pairwise (Disjoint on C)) (B) :
    Pairwise (Disjoint on divide C B) := by
  rintro (_|i|i) (_|j|j) h <;> simp only [onFun,divide] at *
  · exact absurd rfl h
  · exact disjoint_left.mpr fun _ hp hq => hp.2 (mem_iUnion.mpr ⟨_,hq.1⟩)
  · exact disjoint_left.mpr fun _ hp hq => hp.2 (mem_iUnion.mpr ⟨_,hq.1⟩)
  · exact disjoint_left.mpr fun _ hp hq => hq.2 (mem_iUnion.mpr ⟨_,hp.1⟩)
  · exact (hd (show i ≠ j from fun he => h (by rw [he]))).mono inter_subset_left inter_subset_left
  · exact disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  · exact disjoint_left.mpr fun _ hp hq => hq.2 (mem_iUnion.mpr ⟨_,hp.1⟩)
  · exact disjoint_left.mpr fun _ hp hq => hp.2 hq.2
  · exact (hd (show i ≠ j from fun he => h (by rw [he]))).mono sdiff_subset sdiff_subset

variable [Fintype ι] {C : ι → Set Mark}

lemma divide_patch (hc : ∀ i, Patch a (C i)) (hb : Patch a B) :
    ∀ i, Patch a (divide C B i)
  | none => hb.subset (hb.meas.diff (MeasurableSet.iUnion fun i => (hc i).meas)) sdiff_subset
  | some (.inl i) => (hc i).subset ((hc i).meas.inter hb.meas) inter_subset_left
  | some (.inr i) => (hc i).subset ((hc i).meas.diff hb.meas) sdiff_subset

def vector (r : ι → ℕ) (v : ι → ℝ≥0∞) := ∏ i, decay (v i) ^ r i
def product (C : ι → Set Mark) (r : ι → ℕ) (ν : Measure Mark) := vector r (fun i => ν (C i))

lemma split_weight (hc : ∀ i, Patch a (C i)) (hd : Pairwise (Disjoint on C)) (hb : Patch a B)
    (ν : Measure Mark) :
    decay (ν B) = (∏ i, decay (ν (C i ∩ B))) * decay (ν (B \ (⋃ i, C i))) := by
  have hp : Pairwise (Disjoint on fun i => C i ∩ B) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  have he := measure_inter_add_sdiff (μ := ν) B (MeasurableSet.iUnion fun i => (hc i).meas)
  rw [inter_comm,iUnion_inter,measure_iUnion hp (fun i => (hc i).meas.inter hb.meas),
    tsum_fintype] at he
  rw [← he,decay_add,decay_sum]

lemma divide_product (hc : ∀ i, Patch a (C i)) (hd : Pairwise (Disjoint on C)) (hb : Patch a B)
    (r : ι → ℕ) (ν : Measure Mark) :
    product C r ν * decay (ν B) = product (divide C B) (powers r) ν := by
  have he (i) : decay (ν (C i)) ^ r i =
      decay (ν (C i ∩ B)) ^ r i * decay (ν (C i \ B)) ^ r i := by
    rw [← mul_pow,← decay_add,measure_inter_add_sdiff _ hb.meas]
  unfold product vector
  rw [Fintype.prod_option,Fintype.prod_sum_type,split_weight hc hd hb]
  simp only [divide,powers,pow_succ,he,Finset.prod_mul_distrib]
  ac_rfl

end StableHeat.Counting

