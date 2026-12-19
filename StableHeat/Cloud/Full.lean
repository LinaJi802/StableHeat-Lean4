import StableHeat.Cloud.Replace

/-! σ-finite intensity realized in a countable product of finite bins. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal
variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
abbrev Config (E : Type*) [MeasurableSpace E] := ℕ → Bin E

def N (ω : Config E) := Measure.sum fun i => (ω i : Measure E)
instance (ω : Config E) : SFinite (N ω) := by unfold N; infer_instance

lemma mN {b : S → Config E} (hb : Measurable b) {F : S → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun s => ∫⁻ x, F s x ∂N (b s)) := by
  simp only [N,lintegral_sum_measure]
  exact Measurable.tsum fun i => mbin ((measurable_pi_apply i).comp hb) hm

lemma mN_eval {A : Set E} (h : MeasurableSet A) : Measurable (fun ω : Config E => N ω A) := by
  simp only [N,Measure.sum_apply_of_countable]
  exact Measurable.tsum fun i => (Measure.measurable_coe h).comp
    (measurable_subtypeVal.comp (measurable_pi_apply i))

variable (m : Measure E) [SigmaFinite m]
def area (i : ℕ) := disjointed (spanningSets m) i
def part (i : ℕ) := m.restrict (area m i)
lemma marea (i) : MeasurableSet (area m i) :=
  MeasurableSet.disjointed (measurableSet_spanningSets m) i
instance part_finite (i) : IsFiniteMeasure (part m i) := by
  apply isFiniteMeasure_restrict.mpr
  exact ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top m i)).ne

lemma sum_parts : Measure.sum (part m) = m := sum_restrict_disjointed_spanningSets m m
def dist (i) := law (part m i)
instance dist_prob (i) : IsProbabilityMeasure (dist m i) := law_probability _
def prob := Measure.infinitePi (dist m)
instance prob_prob : IsProbabilityMeasure (prob m) := by unfold prob; infer_instance

def injectAt (i : ℕ) (ω : Config E) (x : E) : Config E := update ω i (put (ω i) x)
def add (ω : Config E) (x : E) := injectAt (spanningSetsIndex m x) ω x

lemma minject {b : S → Config E} {x : S → E} {i : S → ℕ}
    (hi : Measurable i) (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun s => injectAt (i s) (b s) (x s)) := by
  have hu (j) : Measurable (fun s => injectAt j (b s) (x s)) :=
    mupdate hb _ (mput ((measurable_pi_apply _).comp hb) hx)
  have he : Measurable (fun p : S × ℕ => injectAt p.2 (b p.1) (x p.1)) :=
    measurable_from_prod_countable_left hu
  exact he.comp (measurable_id'.prodMk hi)

lemma madd {b : S → Config E} {x : S → E} (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun s => add m (b s) (x s)) :=
  minject ((measurableSet_spanningSetsIndex m).comp hx) hb hx

lemma add_N (ω : Config E) (x : E) : N (add m ω x) = N ω + Measure.dirac x := by
  ext A hA
  let i := spanningSetsIndex m x
  rw [add_apply,N,N,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  have hu (j : ℕ) : (add m ω x j : Measure E) A = (ω j : Measure E) A +
      (if j = i then Measure.dirac x A else 0) := by
    by_cases h : j = i
    · subst j; simp only [add,injectAt,i,update_self,ite_true]; rfl
    · change (update ω i (put (ω i) x) j : Measure E) A = _
      rw [update_of_ne h,ite_eq_right h,add_zero]
  simp_rw [hu]
  rw [tsum_add,tsum_ite_eq]

end StableHeat.Cloud
