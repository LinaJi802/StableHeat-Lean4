import StableHeat.Tail.Laplace

/-! A maximal inequality in the tilted law via a first crossing on a finite deterministic grid. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}


variable {Y : World → ℝ}

def Checks (F : ℝ → World → ℝ) (T : ℝ) (ω : World) :=
  ∀ q : ℚ, 0 ≤ F (checkTime 0 T q) ω

structure Pays (a d : ℝ) (μ ν : State) (m T ε : ℝ) (F : ℝ → World → ℝ) (Y : World → ℝ) : Prop where
  read : ∀ t ∈ Icc (0:ℝ) T, Measurable[flow a t] (F t)
  bound : Budget (base a) Y (ε*m)
  covers : ∀ t ∈ Icc (0:ℝ) T, ∀ A, MeasurableSet[flow a t] A → A ⊆ {ω | F t ω < 0} →
    (biased a d μ ν m).real A * m ≤ ∫ ω in A, Y ω ∂base a

namespace Pays
variable (hP : Pays a d μ ν m T ε F Y) (H : Couple a d μ ν m)
include hP H

lemma finite (I : Finset ℝ) (hi : ∀ t ∈ I, t ∈ Icc (0:ℝ) T) :
    (biased a d μ ν m).real (⋃ t ∈ I, {ω | F t ω < 0}) * m ≤
      ∫ ω in ⋃ t ∈ I, {ω | F t ω < 0}, Y ω ∂base a := by
  classical
  let _ := H.prob
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have hr := hi r (Finset.mem_insert_self ..)
    have hk t (ht : t ∈ I) := hi t (Finset.mem_insert_of_mem ht)
    let E := ⋃ t ∈ I, {ω | F t ω < 0}
    have hE : MeasurableSet[flow a r] E := Finset.measurableSet_biUnion I (fun v hv =>
      (flow a).mono (hm v hv).le _ (measurableSet_lt (hP.read _ (hk v hv)) measurable_const))
    have hh := (measurableSet_lt (hP.read _ hr) (measurable_const (a := (0:ℝ)))).diff hE
    have hd : Disjoint E ({ω | F r ω < 0} \ E) := disjoint_sdiff_right
    rw [Finset.set_biUnion_insert,union_comm,← union_sdiff_self,
      measureReal_union hd ((flow a).le _ _ hh) (measure_ne_top _ _) (measure_ne_top _ _),
      setIntegral_union hd ((flow a).le _ _ hh) hP.bound.int.integrableOn
        hP.bound.int.integrableOn,add_mul]
    exact add_le_add (ih hk) (hP.covers _ hr _ hh sdiff_subset)

lemma checks (ht : 0 ≤ T) : Likely (biased a d μ ν m) ε (Checks F T) := by
  classical
  let _ := H.prob
  let Q := biased a d μ ν m
  let E (I : Finset ℚ) := ⋃ t ∈ I.image (checkTime 0 T), {ω | F t ω < 0}
  have hi (I : Finset ℚ) : Q.real (E I) ≤ ε := by
    have hh t (ht' : t ∈ I.image (checkTime 0 T)) : t ∈ Icc (0:ℝ) T := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ht'
      exact check_mem ht q
    exact le_of_mul_le_mul_right ((hP.finite H _ hh).trans
      ((setIntegral_le_integral hP.bound.int hP.bound.nn).trans hP.bound.le)) H.pos
  have hm : Monotone E := by
    intro I J h ω hw
    obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨r,Finset.image_mono _ h hr,hω⟩
  have he : Q.real (⋃ I, E I) ≤ ε :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iUnion_atTop (μ := Q) hm)) (Eventually.of_forall hi)
  refine le_trans (measureReal_mono ?_) he
  intro ω hw
  obtain ⟨q,hq⟩ := not_forall.mp (show ¬ ∀ q, 0 ≤ F (checkTime 0 T q) ω from hw)
  exact mem_iUnion.mpr ⟨{q},mem_iUnion₂.mpr
    ⟨checkTime 0 T q,Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),lt_of_not_ge hq⟩⟩

end Pays

lemma checks_meas (ht : 0 ≤ T) (hm : ∀ t ∈ Icc (0:ℝ) T, Measurable[flow a t] (F t)) :
    MeasurableSet[flow a T] {ω | Checks F T ω} := by
  simp only [Checks,ofPred_forall]
  exact MeasurableSet.iInter fun q => (flow a).mono (check_mem ht q).2 _
    (measurableSet_le measurable_const (hm _ (check_mem ht q)))

end StableHeat.Cut

