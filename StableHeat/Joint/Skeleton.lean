import StableHeat.Joint.Probe

/-! Countably many heat martingales determine all one-sided cluster measures. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Cross

def right (t : ℝ) := 𝓝[rat ∩ Ioi t] t
def left (t : ℝ) := 𝓝[rat ∩ Iio t] t

lemma from_above (t : ℝ) : ∃ u : ℕ → ℚ, (∀ n, t < (u n:ℝ)) ∧
    Tendsto (fun n => (u n:ℝ)) atTop (𝓝 t) := by
  obtain ⟨u,_,hu,h⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
    (fun _ _ h => Rat.cast_le.mpr h) t
  exact ⟨u,hu,h⟩

instance right_nb (t) : NeBot (right t) := by
  obtain ⟨u,hu,h⟩ := from_above t
  exact (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n =>
    (show (u n:ℝ) ∈ rat ∩ Ioi t from ⟨⟨_,rfl⟩,hu n⟩)⟩).neBot

instance left_nb (t) : NeBot (left t) := by
  obtain ⟨u,_,hu,h⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (fun _ _ h => Rat.cast_le.mpr h) t
  exact (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n =>
    (show (u n:ℝ) ∈ rat ∩ Iio t from ⟨⟨_,rfl⟩,hu n⟩)⟩).neBot

variable {l : Filter ℝ} {Z : ℝ → State} {T x : ℝ}

def constantProbe (Z : ℝ → State) (T h x s : ℝ) :=
  eval (Z s) (P (T-s) (heatTest h x))

lemma probe_cluster (hh : 0 < h) (hT : t < T) (hl : l ≤ 𝓝 t) (hm : MapClusterPt μ l Z) (x) :
    MapClusterPt (M (T-t+h) x μ) l (constantProbe Z T h x) := by
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hm
  have he : Tendsto (fun s : ℝ => T-s+h) (U : Filter ℝ) (𝓝 (T-t+h)) :=
    ((tendsto_id.mono_left (hU.trans hl)).const_sub _).add_const _
  refine mapClusterPt_iff_ultrafilter.mpr ⟨U,hU,(M_variable (add_pos
    (sub_pos.mpr hT) hh) he hu x).congr' ?_⟩
  filter_upwards [(hU.trans hl) (gt_mem_nhds hT)] with s hs
  exact (Cut.heat_chain _ (sub_nonneg.mpr (le_of_lt hs)) hh _).symm

lemma identify {μ ν : State} (he : ∀ n : ℕ, ∀ q : ℚ, M (mesh n) q μ = M (mesh n) q ν) :
    μ = ν := by
  refine Physical.state_eq fun n => ae_of_all _ fun x => ?_
  exact congrFun (Rat.denseRange_cast.equalizer (M_space (mesh_pos n) μ)
    (M_space (mesh_pos n) ν) (funext (he n))) x

structure Skeleton (Z : ℝ → State) : Prop where
  compact : ∀ n : ℕ, ∃ K : Set State, IsCompact K ∧ ∀ s ∈ times n, Z s ∈ K
  probes : ∀ T : ℚ, 0 ≤ (T:ℝ) → ∀ n : ℕ, ∀ x : ℚ,
    UniqueCluster (times T) (constantProbe Z T (mesh n) x)

namespace Run
variable (R : Run a μ d)

lemma skeleton : ∀ᵐ w ∂dist a, Skeleton (fun s => R.X s w) := by
  have he (T : ℚ) (hT : 0 ≤ (T:ℝ)) (n : ℕ) (x : ℚ) :=
    (R.heat_fair hT (heatTest_data (mesh_pos n) x).toBB (heat_cont _ _)
      (heatTest_data (mesh_pos n) x).nn).cluster
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => R.compact (Nat.cast_nonneg n)),
    ae_all_iff.mpr (fun T => ae_all_iff.mpr (fun ht =>
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (he T ht n))))] with w hw hh
  exact ⟨hw,hh⟩

end Run
namespace Skeleton
variable (H : Skeleton Z)
include H

lemma unique (ht : 0 ≤ t) (hs : Side l t) (hd : ∀ᶠ r in l, r ∈ rat ∧ 0 ≤ r)
    (hm : MapClusterPt μ l Z) (hn : MapClusterPt ν l Z) : μ = ν := by
  apply identify
  intro n x
  have he (T : ℚ) (hT : t < (T:ℝ)) :
      M (T-t+mesh n) x μ = M (T-t+mesh n) x ν := by
    have hh : ∀ᶠ r in l, r ∈ times T ∧ 0 ≤ r := by
      filter_upwards [hd,hs.1 (ge_mem_nhds hT)] with r hr hr'
      exact ⟨⟨hr.1,hr.2,hr'⟩,hr.2⟩
    have hu := H.probes T (ht.trans hT.le) n x l t hs hh
    have i := probe_cluster (mesh_pos n) hT hs.1 hm x
    have j := probe_cluster (mesh_pos n) hT hs.1 hn x
    have hp := add_pos (sub_pos.mpr hT) (mesh_pos n)
    exact le_antisymm (hu _ _ (M_nn hp _ _) j i) (hu _ _ (M_nn hp _ _) i j)
  obtain ⟨u,hu,h⟩ := from_above t
  have hl := (h.sub_const t).add_const (mesh n)
  rw [sub_self,zero_add] at hl
  exact tendsto_nhds_unique_of_eventuallyEq
    ((Cut.M_time μ (mesh_pos n) x).tendsto.comp hl)
    ((Cut.M_time ν (mesh_pos n) x).tendsto.comp hl) (Eventually.of_forall fun i => he _ (hu i))

lemma limit [NeBot l] (ht : 0 ≤ t) (hs : Side l t) (hd : ∀ᶠ r in l, r ∈ rat ∧ 0 ≤ r) :
    ∃ μ, Tendsto Z l (𝓝 μ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  obtain ⟨K,hK,hk⟩ := H.compact n
  have he : ∀ᶠ r in l, Z r ∈ K := by
    filter_upwards [hd,hs.1 (ge_mem_nhds hn)] with r hr hh
    exact hk r ⟨hr.1,hr.2,hh⟩
  obtain ⟨μ,_,hm⟩ := hK.exists_mapClusterPt (f := l) (u := Z) (le_principal_iff.mpr he)
  exact ⟨μ,hK.tendsto_nhds_of_unique_mapClusterPt he fun _ _ h => H.unique ht hs hd h hm⟩

lemma right_limit (ht : 0 ≤ t) : ∃ μ, Tendsto Z (right t) (𝓝 μ) := by
  have hr : ∀ᶠ r in right t, r ∈ rat ∩ Ioi t := self_mem_nhdsWithin
  exact H.limit ht ⟨nhdsWithin_le_nhds,Or.inr (hr.mono fun _ h => h.2)⟩
    (hr.mono fun _ h => ⟨h.1,ht.trans (le_of_lt h.2)⟩)

lemma left_limit (ht : 0 < t) : ∃ μ, Tendsto Z (left t) (𝓝 μ) := by
  have hr : ∀ᶠ r in left t, r ∈ rat ∩ Iio t := self_mem_nhdsWithin
  have he : left t ≤ 𝓝 t := nhdsWithin_le_nhds
  exact H.limit ht.le ⟨he,Or.inl (hr.mono fun _ h => h.2)⟩
    ((hr.and (he (le_mem_nhds ht))).mono fun _ h => ⟨h.1.1,h.2⟩)

end Skeleton
end StableHeat.Joint
