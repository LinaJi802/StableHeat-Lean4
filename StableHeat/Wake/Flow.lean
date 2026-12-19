import StableHeat.Probe.Choose
import StableHeat.Localize.Response

/-! Absorbing flows with a continuous terminal condition, restricted to any earlier endpoint. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


lemma function_flow₀ (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    functionV a (functionV a f s) t = functionV a f (t+s) := by
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  rcases ht.eq_or_lt with e|e
  · simp [← e]
  exact function_flow ha hf.toBB hf.nn h e

lemma flow (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) :
    Flow (functionV a f) (react a (functionV a f)) := by
  have hh := field_function hf ha hc
  have hn : ∀ r y, 0 ≤ functionV a f r y := fun r => (hf.sol ha r).nn
  exact ⟨hh,hh.power (zero_le_one.trans ha.1.le) hn,hn,duhamel_function hf ha⟩

lemma Flow.solution {G : SpaceTime} (h : Flow G (react a G)) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    functionV a (G 0) t = G t := by
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht]
  have hd := flow_data h 0
  refine unique ha (Free.of_function hd.toBB hd.nn) (hd.mild ha) ?_ ht
  refine Mild.of_standard _ h.base.meas (fun s _ => h.nn s) (fun r hr y => h.eqn r hr.le y)

lemma profile_step (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (x) (hs : 0 ≤ s) :
    functionV a (infiniteTest a t x) s = infiniteTest a (s+t) x := by
  obtain ⟨E⟩ := Lambda_ground ha
  have hh := Flow.solution (Geometric.inputs ha E ht x).fst ha hs
  have he : Geometric.offset t x (Geometric.V a) 0 = infiniteTest a t x := by
    funext y; simp only [Geometric.offset,Geometric.V,Geometric.shape,max_self,zero_add,infiniteTest]
  rw [he] at hh
  rw [hh]
  funext y
  simp only [Geometric.offset,max_eq_left hs,Geometric.V,Geometric.shape,
    infiniteTest]

lemma terminal_cont (ha : a ∈ Ioo (1:ℝ) 2) (n t x) : Continuous (terminal a n t x) := by
  have hf := (spectral.1 a ha).smooth.continuous
  exact (continuous_const.mul (hf.comp (by fun_prop : Continuous (fun y => (y-x)/√t)))).add
    (continuous_const.mul (cloud_cont t x))

lemma back_absorb (ha : a ∈ Ioo (1:ℝ) 2) (n x) (ht : t < T) (hs : s ≤ t) :
    Absorbs a s (backTest a n T x t) := by
  have hd := terminal_data ha n (sub_pos.mpr ht) x
  have hc := terminal_cont ha n (T-t) x
  have hm := (hd.mild ha).meas
  refine ⟨hm.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd),
    _,flow ha (hd.sol ha (t-s)) (hd.continuous_space ha hc _),?_⟩
  intro v hv
  rw [function_flow₀ ha hd (sub_nonneg.mpr hs) (sub_nonneg.mpr hv.2),
    show s-v+(t-s) = t-v by ring]
  rfl

lemma back_order (ha : a ∈ Ioo (1:ℝ) 2) (n x) (ht : t < T) (hs : s ≤ t) :
    cone a T x s ≤ backTest a n T x t s := by
  have hp := sub_pos.mpr ht
  intro y
  rw [cone,show T-s = (t-s)+(T-t) by ring,← profile_step ha hp _ (sub_nonneg.mpr hs)]
  exact (infinite_data ha hp x).ordered (terminal_data ha n hp x) ha
    (fun _ => le_add_of_nonneg_right ((observation_data _ _ hp x).nn _)) (t-s) y

end StableHeat.Growth
