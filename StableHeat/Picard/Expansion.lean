import StableHeat.Picard.State
import StableHeat.Picard.Points

/-! Finite path expansion with nonnegative weights. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

def fade (a d t : ℝ) := exp (-kill a d * t)
lemma fade_pos (a d t) : 0 < fade a d t := exp_pos _
@[simp] lemma fade_zero (a d) : fade a d 0 = 1 := by simp [fade]

def size (a d : ℝ) (μ : State) (ω : World) (p : Mark) := (bill a d μ ω p).toReal
lemma size_nn (a d μ ω p) : 0 ≤ size a d μ ω p := ENNReal.toReal_nonneg

def beam (a d : ℝ) (μ : State) (w t : ℝ) : State :=
  ⟨(ENNReal.ofReal w * survival a d t) • diffuse t μ, ⟨by
    rw [smul_apply,smul_eq_mul,diffuse_total,survival]
    finiteness⟩⟩
def source (a d : ℝ) (μ : State) (ω : World) (p : Mark) (t : ℝ) : State :=
  if p.1 ≤ t then beam a d (atom p.2.1) (size a d μ ω p) (t-p.1) else 0

@[simp] lemma beam_initial (a d μ) : beam a d μ 1 0 = μ := by
  apply FiniteMeasure.toMeasure_injective
  simp [beam,survival,diffuse]

lemma beam_eval {w} (hw : 0 ≤ w) (a d μ) (ht : 0 ≤ t) (hf : BB f) :
    eval (beam a d μ w t) f = w * fade a d t * eval μ (P t f) := by
  change (∫ x, f x ∂(ENNReal.ofReal w * survival a d t) • diffuse t μ) = _
  rw [integral_smul_measure,diffuse_dual μ ht hf,survival,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]; rfl

variable (h : Good a d μ ω)

lemma Good.source_response (ha : 0 < a) (hd : 0 ≤ d) (hp : p ∈ h.points T) (t) :
    (source a d μ ω p t : Measure ℝ) = response a d μ t ω p := by
  have hb : ENNReal.ofReal (size a d μ ω p) = bill a d μ ω p :=
    ENNReal.ofReal_toReal (by rw [h.bill_eq ha hd (h.has_atom hp)]; finiteness)
  simp only [response,mem_Ioc,(h.supported hp).1,true_and,source]
  split
  · simp [beam,hb]
  · rfl

lemma coe_sum {ι : Type*} (s : Finset ι) (F : ι → State) :
    ((∑ i ∈ s, F i : State) : Measure ℝ) = ∑ i ∈ s, (F i : Measure ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx,FiniteMeasure.toMeasure_add,ih,Finset.sum_insert hx]

lemma Good.raw_sum (ha : 0 < a) (hd : 0 ≤ d) (ht : t ≤ T) :
    rawState a d μ t ω = ((beam a d μ 1 t +
      ∑ p ∈ h.points T, source a d μ ω p t : State) : Measure ℝ) := by
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA,FiniteMeasure.toMeasure_add,coe_sum,add_apply,_root_.sum_apply]
  congr 1
  · simp [beam,first]
  · refine (h.lsum (fun p hp => ?_)).trans (Finset.sum_congr rfl fun p hp => by
      rw [h.source_response ha hd hp])
    simp only [response] at hp
    split at hp
    · rename_i hs
      refine ⟨⟨hs.1,hs.2.trans ht⟩,pos_iff_ne_zero.mpr fun hb => ?_⟩
      simp [hb] at hp
    · simp at hp

include h in
lemma Good.raw (ha : 0 < a) (hd : 0 ≤ d) (t) :
    (state a d μ t ω : Measure ℝ) = rawState a d μ t ω := by
  apply trimState_eq
  rw [h.raw_sum ha hd (le_refl t)]
  exact measure_lt_top _ _

lemma Good.expansion (ha : 0 < a) (hd : 0 ≤ d) (ht : t ≤ T) :
    state a d μ t ω = beam a d μ 1 t + ∑ p ∈ h.points T, source a d μ ω p t :=
  FiniteMeasure.toMeasure_injective ((h.raw ha hd t).trans (h.raw_sum ha hd ht))

include h in
lemma Good.initial (ha : 0 < a) (hd : 0 ≤ d) : state a d μ 0 ω = μ := by
  rw [h.expansion ha hd (le_refl 0),beam_initial,Finset.sum_eq_zero,add_zero]
  intro p hp
  exact ((h.supported hp).1.not_ge (h.supported hp).2).elim

end StableHeat.Cut
