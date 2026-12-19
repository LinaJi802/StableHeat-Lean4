import StableHeat.Order
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases

/-!
# Existence of a smooth curve to be enclosed

A smooth cutoff outside a large ball gives an ODE on a fixed time interval by
Picard–Lindelöf. The enclosure argument subsequently proves the cutoff is never
active on [0,10]. No a priori global existence assertion for the polynomial
system is required.
-/
noncomputable section
namespace StableHeat.Cert
open Set Real Filter Topology Metric
open scoped NNReal ContDiff

abbrev Coord := Fin 4
abbrev Vec := Coord → ℝ

def rhs (a x : ℝ) (y : Vec) : Vec :=
  ![(a-1) * (y 1 - x) * y 0, 1 - 2/(a-1) + 2*y 0 + (x-y 1)*y 1,
    y 3, x*y 3 + 2*(a*y 0-1)*y 2]

def start (w : ℝ) : Vec := ![w,0,1,0]

def window := Ioo (-1:ℝ) 11
def cutoff : ℝ := 1000000

theorem covers : Icc (0:ℝ) 10 ⊆ window := by
  intro t ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem rhs_smooth (a : ℝ) : ContDiff ℝ ∞ (Function.uncurry (rhs a)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, rhs] <;> fun_prop

structure Curve (a w : ℝ) where
  y : ℝ → Vec
  init : y 0 = start w
  smooth : ContDiffOn ℝ ∞ y window
  ode : ∀ t ∈ window, ‖y t‖ ≤ cutoff → HasDerivAt y (rhs a t (y t)) t

theorem exists_curve (a w : ℝ) : Nonempty (Curve a w) := by
  let b : ContDiffBump (0 : ℝ × Vec) :=
    ⟨cutoff,cutoff+1,by norm_num [cutoff],by linarith⟩
  let F := (⇑b : (ℝ × Vec) → ℝ) • Function.uncurry (rhs a)
  have hc : HasCompactSupport F := b.hasCompactSupport.smul_right
  have hs : ContDiff ℝ ∞ F := b.contDiff.smul (rhs_smooth a)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hs.continuous
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  let t₀ : Icc (-1:ℝ) 11 := ⟨0,by constructor <;> norm_num⟩
  have hp : IsPicardLindelof (fun t y => F (t,y)) t₀ (start w) (L * 11) 0 L K := by
    constructor
    · intro t _ht
      have h : LipschitzWith K (fun y => F (t, y)) := by
        simpa [Function.comp_def] using hK.comp (LipschitzWith.prodMk_left t)
      exact h.lipschitzOnWith
    · intro y _
      exact (hs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun t _ y _ => hC (t,y)
    · norm_num [t₀]
  obtain ⟨y,hy,hdy⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hder (t : ℝ) (ht : t ∈ window) : HasDerivAt y (F (t,y t)) t :=
    (hdy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have smooth : ContDiffOn ℝ ∞ y window := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr fun t ht => (hder t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen window from isOpen_Ioo)]
      refine ⟨fun t ht => (hder t ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have h : ContDiffOn ℝ n (fun t => F (t,y t)) window :=
        (contDiff_infty.mp hs n).comp_contDiffOn (contDiffOn_id.prodMk ih)
      exact h.congr fun t ht => (hder t ht).deriv
  refine ⟨⟨y,hy,smooth,fun t ht hn => (hder t ht).congr_deriv ?_⟩⟩
  have ht' : ‖t‖ ≤ cutoff := by
    rw [Real.norm_eq_abs,abs_le]
    unfold cutoff
    constructor <;> linarith [ht.1,ht.2]
  have hb : (t,y t) ∈ closedBall (0:ℝ × Vec) b.rIn := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ht' hn
  simp [F,b.one_of_mem_closedBall hb,Function.uncurry]

namespace Curve
variable {a w : ℝ} (P : Curve a w)

def atCoord (i : Coord) (t : ℝ) := P.y t i

lemma coordSmooth (i : Coord) : ContDiffOn ℝ ∞ (P.atCoord i) window :=
  contDiffOn_pi.mp P.smooth i

lemma deriv_eq {t : ℝ} (ht : t ∈ window) (hn : ‖P.y t‖ < cutoff) (i : Coord) :
    deriv (P.atCoord i) =ᶠ[𝓝 t] (fun x => rhs a x (P.y x) i) := by
  have op : window ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have cn := (P.smooth.continuousOn.continuousAt op).norm
  filter_upwards [op,cn.eventually (gt_mem_nhds hn)] with x hx hb
  exact (hasDerivAt_pi.mp (P.ode x hx (le_of_lt hb)) i).deriv

def shot (h : ∀ t ∈ Icc (0:ℝ) 10, ‖P.y t‖ < cutoff) : Shot a w where
  w := P.atCoord 0
  u := P.atCoord 1
  g := P.atCoord 2
  v := P.atCoord 3
  init_w := by simp [atCoord, P.init, start]
  init_u := by simp [atCoord, P.init, start]
  init_g := by simp [atCoord, P.init, start]
  init_v := by simp [atCoord, P.init, start]
  dw t ht := (hasDerivAt_pi.mp (P.ode t (covers ht) (h t ht).le) 0).hasDerivWithinAt
  du t ht := (hasDerivAt_pi.mp (P.ode t (covers ht) (h t ht).le) 1).hasDerivWithinAt
  ode := ⟨fun t ht => (hasDerivAt_pi.mp (P.ode t (covers ht) (h t ht).le) 2).hasDerivWithinAt,
    fun t ht => (hasDerivAt_pi.mp (P.ode t (covers ht) (h t ht).le) 3).hasDerivWithinAt⟩

end Curve
end StableHeat.Cert
