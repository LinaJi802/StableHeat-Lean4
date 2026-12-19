import checks.TestedAmplitudes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}

structure Reading (P : Measure Ω) (ℱ : Filtration ℝ m)
    (u : SPDE.Density Ω) (F : Ω → Lone T) : Prop where
  pred : SPDE.Predictable ℱ u
  represents : Represents P u F
  pos : ∀ᵐ w ∂P, Positive (F w)

lemma Reading.zero (P : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) :
    Reading P ℱ 0 (fun _ => (0 : Lone T)) := by
  exact ⟨measurable_const,ae_of_all _ fun _ => (Lp.coeFn_zero ℝ 1 (strip T)).symm,
    ae_of_all _ fun _ => (Lp.coeFn_zero ℝ 1 (strip T)).mono fun _ hz => by
      rw [hz]; exact le_rfl⟩

lemma reading_sample [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) :
    Reading P ℱ (R.field d μ) (sampleField R μ T d) := by
  have h := R.regular ha hd μ
  exact ⟨h.predictable,packed_represents (h.finite T),
    ae_of_all _ fun w => packed_positive (fun z => h.nonneg z.1 w z.2)⟩

lemma reading_average (hp : PastField ℱ F) (hn : ∀ᵐ w ∂P, Positive (F w)) (l) :
    Reading P ℱ (historyAverage l F) (fun w => delayed l (F w)) := by
  refine ⟨historyAverage_pred hp _,history_represents _ _ _,?_⟩
  filter_upwards [hn] with w hw
  exact (historyAverage_ae l F w).mono fun z hz =>
    (history_bounds w hw l z.1 z.2).1.trans_eq hz

theorem reading_limit (hp : PastField ℱ F) (hn : ∀ᵐ w ∂P, Positive (F w))
    (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ Reading P ℱ (selectedField κ F) F := by
  obtain ⟨κ,hκ,hpred,h⟩ := predictable_version hp hm hi
  exact ⟨κ,hκ,hpred,h.mono fun _ hw => hw.mono fun _ hz => hz.2,hn⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Reading.zero
#print axioms Manuscript.Mesh.reading_sample
#print axioms Manuscript.Mesh.reading_average
#print axioms Manuscript.Mesh.reading_limit

