import StableHeat.Counting.Disjoint

/-! Finite-intensity tests with a bounded upper time suffice to determine measurability of the entire random measure. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

structure Patch (a : ℝ) (B : Set Mark) : Prop where
  meas : MeasurableSet B
  finite : intensity a B < ∞
  upper : ∃ t : ℝ, ∀ p ∈ B, p.1 ≤ t

lemma Patch.subset (h : Patch a B) (hm : MeasurableSet D) (hd : D ⊆ B) : Patch a D := by
  obtain ⟨t,ht⟩ := h.upper
  exact ⟨hm,(measure_mono hd).trans_lt h.finite, t,fun p hp => ht p (hd hp)⟩

def cover (a : ℝ) (n : ℕ) := spanningSets (intensity a) n ∩ {p : Mark | p.1 ≤ n}

lemma cover_patch (a n) : Patch a (cover a n) :=
  ⟨(measurableSet_spanningSets _ _).inter (measurableSet_le measurable_fst measurable_const),
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top _ _),n,fun _ h => h.2⟩
lemma cover_mono (a) : Monotone (cover a) :=
  fun i _ h p hp => ⟨spanningSets_mono h hp.1,le_trans (show p.1 ≤ (i:ℝ) from hp.2) (Nat.cast_le.mpr h)⟩
lemma cover_all (a) : ⋃ n, cover a n = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; trivial)
  obtain ⟨k,hk⟩ := exists_nat_ge p.1
  exact mem_iUnion.mpr ⟨max n k, spanningSets_mono (le_max_left ..) hn,
    hk.trans (Nat.cast_le.mpr (le_max_right ..))⟩

lemma measure_limit (a) {X : Ω → Measure Mark} (B : Set Mark)
    (h : ∀ n, Measurable (fun ω => X ω (B ∩ cover a n))) :
    Measurable (fun ω => X ω B) := by
  refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.mpr fun ω => ?_)
  have he : Monotone (fun n => B ∩ cover a n) := fun _ _ h =>
    inter_subset_inter_right B (cover_mono a h)
  have hl := tendsto_measure_iUnion_atTop (μ := X ω) he
  rw [← inter_iUnion,cover_all,inter_univ] at hl
  exact hl

lemma measurable_law (a) {X : Ω → Measure Mark}
    (h : ∀ B, Patch a B → Measurable (fun ω => X ω B)) : Measurable X := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => measure_limit a B fun n => ?_
  exact h _ ((cover_patch a n).subset (hB.inter (cover_patch a n).meas) inter_subset_right)

def decay (x : ℝ≥0∞) := if x = ∞ then 0 else exp (-x.toReal)
def recover (x : ℝ) := if x = 0 then (∞:ℝ≥0∞) else ENNReal.ofReal (-log x)
lemma decay_meas : Measurable decay := by
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
lemma recover_meas : Measurable recover := by
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
lemma recover_decay (x) : recover (decay x) = x := by
  by_cases h : x = ∞
  · simp [recover,decay,h]
  rw [decay,ite_eq_right h,recover,ite_eq_right (exp_pos _).ne',log_exp,neg_neg,
    ENNReal.ofReal_toReal h]
lemma decay_mem (x) : decay x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x = ∞
  · simp [decay,h]
  rw [decay,ite_eq_right h]
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
lemma decay_add (x y) : decay (x+y) = decay x * decay y := by
  by_cases hx : x = ∞
  · simp [hx,decay]
  by_cases hy : y = ∞
  · simp [hy,decay]
  simp only [decay,ite_eq_right hx,ite_eq_right hy,ite_eq_right (ENNReal.add_ne_top.mpr ⟨hx,hy⟩),
    ENNReal.toReal_add hx hy,neg_add,exp_add]
lemma decay_sum (c : ι → ℝ≥0∞) (S : Finset ι) : decay (∑ i ∈ S, c i) = ∏ i ∈ S, decay (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [decay]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,decay_add,ih]

end StableHeat.Counting

