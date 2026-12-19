import checks.LocalProductComparison

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def plain (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (t : ℝ) (w : World) :=
  track a d u f w t * track a d v g w t
def fullValue (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (L t : ℝ) (w : World) :=
  reduction L t * plain a d u v f g t w
def pairProduct (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (L : ℝ) :=
  held (pairExit a d u v f g) (fullValue a d u v f g L)

lemma product_read (a d u v) (hf : Mask f L) (hg : Mask g L) (t) :
    Measurable[flow a t] (pairProduct a d u v f g L t) := by
  have hτ := pair_stops a d u v hf hg
  exact (reduction_read hτ L t).mul ((test_read hτ d u hf t).mul (test_read hτ d v hg t))

lemma cap_late (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v) (t : ℝ) :
    ∀ᵐ w ∂base a, ∀ᶠ n : ℕ in atTop, ↑t < alarm (overCap a d u v n) w := by
  filter_upwards [bounded_net ha hd u (t+1),bounded_net ha hd v (t+1)] with w h₁ h₂
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (max c b)
  filter_upwards [eventually_ge_atTop n] with k hk
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_one t)) (inf_lower ?_)
  rintro _ ⟨q,rfl,hq,he⟩
  rw [WithTop.coe_le_coe]
  by_contra! hh
  have hu := max_le_max (hc q ⟨hq,hh.le⟩) (hb q ⟨hq,hh.le⟩)
  exact he.not_ge (sub_nonpos.mpr (hu.trans (hn.le.trans (by exact_mod_cast hk))))

lemma halt_eq_pair (h : ↑t < alarm (overCap a d u v K) w) :
    haltTime (pairLimitTime a d u v f g K) t w = haltTime (pairExit a d u v f g) t w := by
  rw [← WithTop.coe_eq_coe,halt_coe,halt_coe,pairLimitTime,min_assoc,min_eq_right h.le]

lemma bond_exact (hf : Mask f L) (hg : Mask g L)
    (hu : Ordered (evolve a d u t w)) (hv : Ordered (evolve a d v t w)) :
    ∀ᶠ n : ℕ in atTop, discounted a d u v f g L n t w = fullValue a d u v f g L t w := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (net (evolve a d u t w)) (net (evolve a d v t w)))
  filter_upwards [eventually_ge_atTop n] with k hk
  have h := max_le_iff.mp (hn.le.trans (Nat.cast_le.mpr hk))
  have hx : track a d u f w t ∈ Icc (0:ℝ) k :=
    ⟨(hf.mass hu).1,(hf.mass hu).2.trans h.1⟩
  have hy : track a d v g w t ∈ Icc (0:ℝ) k :=
    ⟨(hg.mass hv).1,(hg.mass hv).2.trans h.2⟩
  simp only [discounted,fullValue,bond,plain,clip,cap_mem hx,cap_mem hy]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.product_read
#print axioms StableHeat.Cut.Concentration.cap_late
#print axioms StableHeat.Cut.Concentration.halt_eq_pair
#print axioms StableHeat.Cut.Concentration.bond_exact

