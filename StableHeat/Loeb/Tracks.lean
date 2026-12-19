import StableHeat.Loeb.Measure

/-! Tracking variables along the ultrafilter. A single joint sample space works for all sequences and all time horizons. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}

def Tracks {E : Type*} [TopologicalSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (x : Sample Ω → E) :=
  ∀ᵐ w ∂law P, Tendsto (fun n => X n (w.get n)) L (𝓝 (x w))

namespace Tracks
variable {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
  {F : ℕ → Ω → E} {f : Sample Ω → E} {G : ℕ → Ω → H} {g : Sample Ω → H}

lemma const (P : Measure Ω) [IsProbabilityMeasure P] (e : E) :
    Tracks P (fun _ _ => e) (fun _ => e) :=
  ae_of_all _ fun _ => tendsto_const_nhds

lemma deterministic {u : ℕ → E} {e : E} (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Tendsto u atTop (𝓝 e)) : Tracks P (fun n _ => u n) (fun _ => e) :=
  ae_of_all _ fun _ => h.mono_left finer

lemma map (h : Tracks P F f) {φ : E → H} (hp : Continuous φ) :
    Tracks P (fun n ω => φ (F n ω)) (fun w => φ (f w)) :=
  Eventually.mono h fun _ hw => hp.continuousAt.tendsto.comp hw

lemma pair (h : Tracks P F f) (k : Tracks P G g) :
    Tracks P (fun n ω => (F n ω,G n ω)) (fun w => (f w,g w)) :=
  (Eventually.and h k).mono fun _ hw => hw.1.prodMk_nhds hw.2

lemma congr (h : Tracks P F f) {F' : ℕ → Ω → E} {f' : Sample Ω → E}
    (hm : ∀ n, MeasurableSet {ω | F n ω = F' n ω})
    (he : ∀ᶠ n in L, F n =ᵐ[P] F' n) (hf : f =ᵐ[law P] f') :
    Tracks P F' f' := by
  have hu := ae_event (P := P) hm he
  filter_upwards [h,hf,hu] with w hw he he'
  rw [← he]; exact hw.congr' he'

lemma eq [T2Space E] (h : Tracks P F f) {f' : Sample Ω → E} (k : Tracks P F f') :
    f =ᵐ[law P] f' :=
  (Eventually.and h k).mono fun _ hw => tendsto_nhds_unique hw.1 hw.2

lemma sub (h : Tracks P X x) (k : Tracks P Y y) :
    Tracks P (fun n ω => X n ω - Y n ω) (fun w => x w-y w) :=
  (Eventually.and h k).mono fun _ hw => hw.1.sub hw.2
lemma add (h : Tracks P X x) (k : Tracks P Y y) :
    Tracks P (fun n ω => X n ω + Y n ω) (fun w => x w+y w) :=
  (Eventually.and h k).mono fun _ hw => hw.1.add hw.2
lemma mul (h : Tracks P X x) (k : Tracks P Y y) :
    Tracks P (fun n ω => X n ω * Y n ω) (fun w => x w*y w) :=
  (Eventually.and h k).mono fun _ hw => hw.1.mul hw.2
lemma abs (h : Tracks P X x) :
    Tracks P (fun n ω => |X n ω|) (fun w => |x w|) :=
  h.map continuous_abs

lemma bounded (h : Tracks P X x) (hb : ∀ n ω, |X n ω| ≤ C) :
    ∀ᵐ w ∂law P, |x w| ≤ C :=
  Eventually.mono h fun _ hw => le_of_tendsto' hw.abs (fun _ => hb _ _)

lemma nonneg (h : Tracks P X x) (hb : ∀ n ω, 0 ≤ X n ω) :
    ∀ᵐ w ∂law P, 0 ≤ x w :=
  Eventually.mono h fun _ hw => ge_of_tendsto' hw (fun _ => hb _ _)

lemma event_indicator (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω) (c : ℝ) :
    Tracks P (fun n => (A n).indicator (fun _ => c)) ((ev A).indicator fun _ => c) := by
  apply ae_of_all
  intro w
  by_cases hw : w ∈ ev A
  · rw [indicator_of_mem hw]
    exact tendsto_const_nhds.congr' (Eventually.mono hw fun _ h => (indicator_of_mem h _).symm)
  · rw [indicator_of_notMem hw]
    have hn : w ∈ ev (fun n => (A n)ᶜ) := by rw [ev_compl]; exact hw
    exact tendsto_const_nhds.congr' (Eventually.mono hn fun _ h => (indicator_of_notMem h _).symm)

end Tracks
end StableHeat.Loeb
