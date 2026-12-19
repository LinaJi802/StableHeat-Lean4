import StableHeat.SPDE.Evaluation

/-!
# Dyadic time partitions

A cell is open at the left. We keep both endpoints since a time derivative
will be tested against the measure at the right endpoint, whereas the
Laplacian is evaluated at the left endpoint of a cell.
-/
noncomputable section
namespace StableHeat.SPDE.Grid
open Set MeasureTheory Filter Topology Real

def cell : ℕ → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0,s,t,_ => (s,t)
  | n+1,s,t,r => if r ≤ (s+t)/2 then cell n s ((s+t)/2) r else cell n ((s+t)/2) t r

variable {s t T r v : ℝ} {n : ℕ}

lemma stopped_subset : Ioc (min s v) (min t v) ⊆ Ioc s t := by
  intro x hx
  have hv : x ≤ v := (le_min_iff.mp hx.2).2
  exact ⟨(min_lt_iff.mp hx.1).resolve_right (not_lt.mpr hv),(le_min_iff.mp hx.2).1⟩

lemma bounds (n : ℕ) (hr : r ∈ Ioc s t) :
    s ≤ (cell n s t r).1 ∧ (cell n s t r).1 ≤ r ∧ r ≤ (cell n s t r).2 ∧
    (cell n s t r).2 ≤ t ∧ (cell n s t r).2 - (cell n s t r).1 ≤ (t-s)*(1/2)^n := by
  induction n generalizing s t with
  | zero => simp only [cell,pow_zero,mul_one]; exact ⟨le_rfl,hr.1.le,hr.2,le_rfl,le_rfl⟩
  | succ n ih =>
    rw [cell,pow_succ]
    have hs := hr.1.trans_le hr.2
    split
    next h =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih (s := s) (t := (s+t)/2) ⟨hr.1,h⟩
      exact ⟨h₁,h₂,h₃,h₄.trans (by linarith),h₅.trans_eq (by ring)⟩
    next h =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih (s := (s+t)/2) (t := t) ⟨lt_of_not_ge h,hr.2⟩
      exact ⟨le_trans (by linarith) h₁,h₂,h₃,h₄,h₅.trans_eq (by ring)⟩

lemma cells (n : ℕ) (hr : r ∈ Ioc s t) :
    (cell n s t r).1 ∈ Icc s t ∧ (cell n s t r).2 ∈ Icc s t := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := bounds n hr
  exact ⟨⟨h₁,h₂.trans hr.2⟩,hr.1.le.trans h₃,h₄⟩

lemma converges (hr : r ∈ Ioc s t) :
    Tendsto (fun n => (cell n s t r).1) atTop (𝓝[Icc s t] r) ∧
    Tendsto (fun n => (cell n s t r).2) atTop (𝓝[≥] r) := by
  have he : Tendsto (fun n : ℕ => (t-s)*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (t-s)
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (cells n hr).1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => r - (t-s)*(1/2)^n) atTop (𝓝 r) by
        simpa using (tendsto_const_nhds (x := r)).sub he)
      tendsto_const_nhds (fun n => ?_) (fun n => (bounds n hr).2.1)
    linarith only [(bounds n hr).2.2.2.2,(bounds n hr).2.2.1]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (bounds n hr).2.2.1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => r + (t-s)*(1/2)^n) atTop (𝓝 r) by
        simpa using (tendsto_const_nhds (x := r)).add he)
      (fun n => (bounds n hr).2.2.1) (fun n => ?_)
    linarith only [(bounds n hr).2.2.2.2,(bounds n hr).2.1]

abbrev Signal := ℝ → ℝ → ℝ → ℝ

def Good (T : ℝ) (f : Signal) : Prop :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, IntegrableOn (f a b) (Ioc 0 T)

def sample (f : Signal) (n : ℕ) (s t r : ℝ) := f (cell n s t r).1 (cell n s t r).2 r

def block (f : Signal) (n : ℕ) (v s t : ℝ) :=
  ∫ r in Ioc (min s v) (min t v), sample f n s t r

variable {f : Signal}

lemma sample_l (f : Signal) (n : ℕ) (s t v : ℝ) :
    EqOn (sample f (n+1) s t) (sample f n s ((s+t)/2)) (Ioc (min s v) (min ((s+t)/2) v)) := by
  intro r hr
  simp only [sample,cell,ite_eq_left (le_min_iff.mp hr.2).1]

lemma sample_r (f : Signal) (n : ℕ) (s t v : ℝ) :
    EqOn (sample f (n+1) s t) (sample f n ((s+t)/2) t) (Ioc (min ((s+t)/2) v) (min t v)) := by
  intro r hr
  have e : (s+t)/2 < r := (stopped_subset hr).1
  simp only [sample,cell,ite_eq_right e.not_ge]

lemma Good.integrable (hf : Good T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (v) (n) : IntegrableOn (sample f n s t) (Ioc (min s v) (min t v)) := by
  induction n generalizing s t with
  | zero =>
    exact (hf s ⟨hs,hst.trans ht⟩ t ⟨hs.trans hst,ht⟩).mono_set
      (stopped_subset.trans (Ioc_subset_Ioc hs ht))
  | succ n ih =>
    have hl : s ≤ (s+t)/2 := by linarith
    have hr : (s+t)/2 ≤ t := by linarith
    rw [← Ioc_union_Ioc_eq_Ioc (min_le_min_right v hl) (min_le_min_right v hr)]
    exact ((ih hs hl (hr.trans ht)).congr_fun (sample_l f n s t v).symm measurableSet_Ioc).union
      ((ih (hs.trans hl) hr ht).congr_fun (sample_r f n s t v).symm measurableSet_Ioc)

lemma Good.split (hf : Good T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (v) (n) : block f (n+1) v s t = block f n v s ((s+t)/2) + block f n v ((s+t)/2) t := by
  have hl : s ≤ (s+t)/2 := by linarith
  have hr : (s+t)/2 ≤ t := by linarith
  have h := hf.integrable hs hst ht v (n+1)
  unfold block
  rw [← Ioc_union_Ioc_eq_Ioc (min_le_min_right v hl) (min_le_min_right v hr),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h.mono_set (Ioc_subset_Ioc_right (min_le_min_right v hr)))
      (h.mono_set (Ioc_subset_Ioc_left (min_le_min_right v hl))),
    setIntegral_congr_fun measurableSet_Ioc (sample_l f n s t v),
    setIntegral_congr_fun measurableSet_Ioc (sample_r f n s t v)]

lemma Good.limit (hf : Good T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (v) {B : ℝ} (hb : ∀ n, ∀ r ∈ Ioc (min s v) (min t v), |sample f n s t r| ≤ B)
    {g : ℝ → ℝ} (hg : ∀ r ∈ Ioc (min s v) (min t v),
      Tendsto (fun n => sample f n s t r) atTop (𝓝 (g r))) :
    Tendsto (fun n => block f n v s t) atTop (𝓝 (∫ r in Ioc (min s v) (min t v), g r)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hf.integrable hs hst ht v n).aestronglyMeasurable)
    (integrableOn_const (by finiteness)) ?_ ((ae_restrict_mem measurableSet_Ioc).mono hg)
  exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
    rw [Real.norm_eq_abs]; exact hb _ _ hr

end StableHeat.SPDE.Grid
