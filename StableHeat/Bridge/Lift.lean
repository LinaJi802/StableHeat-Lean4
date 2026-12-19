import StableHeat.Loeb.Lift
import StableHeat.Bridge.Plan
import StableHeat.Strong.UI

/-! Lifting finite predictable schedules from the limit to the canonical cutoff spaces. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}


lemma fibre {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m}
    {G : Poisson.Field Ω} (h : Plan a ℱ t s G) (ω : Ω) :
    Integrable (G ω) (intensity a) := by
  obtain ⟨D,_,hd,he⟩ := h.finite
  exact (hd _ (he ω)).2

structure Matched (a s t : ℝ) (G : Poisson.Field Space) (Y : ℕ → Poisson.Field World) : Prop where
  plan : ∀ n, Plan a (flow a) t s (Y n)
  bounded : ∃ C, ∀ n ω, (∫ p, |Y n ω p| ∂intensity a) ≤ C
  equal : ∀ᵐ w ∂dist a, ∀ᶠ n in L, Y n (w.get n) = G w

theorem lift_plan (h : Plan a (stages a) t s G) : ∃ Y, Matched a s t G Y := by
  classical
  induction h with
  | zero s =>
    exact ⟨fun _ _ _ => 0,fun _ => .zero _,⟨0,by simp⟩,ae_of_all _ fun _ => Eventually.of_forall
      fun _ => rfl⟩
  | @branch s F G B _ hB hf hg ih ik =>
    obtain ⟨H,hH⟩ := ih
    obtain ⟨J,hJ⟩ := ik
    obtain ⟨C,hC⟩ := hH.bounded
    obtain ⟨D,hD⟩ := hJ.bounded
    obtain ⟨A,hA,ha⟩ := lift_event (base a) ((flow a).le s) hB
    refine ⟨fun n => (A n).piecewise (H n) (J n),
      fun n => .branch _ (hA n) (hH.plan n) (hJ.plan n),⟨max C D,fun n ω => ?_⟩,?_⟩
    · by_cases hw : ω ∈ A n
      · simpa only [piecewise_eq_of_mem _ _ _ hw] using (hC n ω).trans (le_max_left C D)
      · simpa only [piecewise_eq_of_notMem _ _ _ hw] using (hD n ω).trans (le_max_right C D)
    filter_upwards [ha,hH.equal,hJ.equal] with w hw hh hj
    by_cases he : w ∈ B
    · filter_upwards [show ∀ᶠ n in L, w.get n ∈ A n from hw.mp he,hh] with n hn hn'
      simp [he,hn,hn']
    have hc : w ∈ ev (fun n => (A n)ᶜ) := by rw [ev_compl]; exact mt hw.mpr he
    filter_upwards [show ∀ᶠ n in L, w.get n ∉ A n from hc,hj] with n hn hn'
    simp [he,hn,hn']
  | @cons s r F hs hr ht f hf tail ih =>
    obtain ⟨H,hH⟩ := ih
    obtain ⟨C,hC⟩ := hH.bounded
    refine ⟨fun n w p => f p+H n w p,fun n => .cons hs hr ht hf (hH.plan n),
      ⟨(∫ p, |f p| ∂intensity a)+C,fun n ω => ?_⟩,?_⟩
    · have hi := fibre (hH.plan n) ω
      refine (integral_mono (hf.integrable.add hi).abs (hf.integrable.abs.add hi.abs)
        (fun p => abs_add_le (f p) (H n ω p))).trans ?_
      rw [integral_add' hf.integrable.abs hi.abs]
      exact add_le_add le_rfl (hC n ω)
    filter_upwards [hH.equal] with w hw
    filter_upwards [hw] with n hn
    rw [hn]

end StableHeat.Joint

