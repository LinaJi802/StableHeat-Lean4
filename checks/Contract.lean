import checks.Specification
import StableHeat

/-!
# Contract checks for the theorem stated independently in Specification.lean

For *any* fixed filtration and raw noise we verify both directions of
Definition 1.1. Neither the initial condition nor càdlàg paths of the
stochastic integral are required as additional hypotheses in that file.
-/
noncomputable section
namespace Manuscript
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open StableHeat.HalfLine
universe u

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : Rain a P 𝓕} {t : ℝ≥0} {F : Ω → Mark → ℝ} {Z : Ω → ℝ}

def bundle (hn : IsNoise a P 𝓕 N) : Rain a P 𝓕 :=
  ⟨N,hn.right,hn.complete,hn.measurable,hn.positive,hn.adapted,hn.counts,hn.independent,hn.future⟩

theorem noise (R : Rain a P 𝓕) : IsNoise a P 𝓕 R.N :=
  ⟨R.usual,R.complete,R.measurable,R.support,R.adapted,R.counts,R.disjoint,R.future⟩

theorem elementary_iff {r : ℝ≥0} :
    Elementary a 𝓕 t r F ↔ Schedule a 𝓕 t r F := by
  constructor
  · intro h
    induction h with
    | zero r => exact .zero r
    | choose B hB _ _ i j => exact .branch B hB i j
    | extend hr hs hf hb ht hn _ ih => exact .cons hr hs ⟨hf,hb,ht,hn⟩ ih
  intro h
  induction h with
  | zero r => exact .zero r
  | branch B hB _ _ i j => exact .choose B hB i j
  | cons hr hs h _ ih => exact .extend hr hs h.meas h.size h.time h.finite ih

theorem integral_iff (R : Rain a P 𝓕) :
    Integral a P 𝓕 R.N t F Z ↔ Compensated R t F Z := by
  unfold Integral Compensated
  simp only [elementary_iff]
  rfl

variable [IsProbabilityMeasure P]

theorem solution_iff (R : Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2) :
    Solution a P 𝓕 R.N μ X v ↔ WeakEquation R μ X v := by
  constructor
  · rintro ⟨had,hc,hn,hp,hr,he⟩
    apply (fixed_times_iff ha).mp
    refine ⟨had,hc,hn,hp,hr,fun φ hf hk t => ?_⟩
    obtain ⟨I,hi,heq⟩ := he φ hf hk
    have hi' := (integral_iff R).mp (hi t)
    apply compensated_iff.mpr
    apply ((compensated_iff.mp hi').toLocal.congr
      (Y := StableHeat.Statement.residual μ X φ t) ?_).prob t.coe_nonneg
    filter_upwards [heq] with w hw
    unfold StableHeat.Statement.residual
    rw [hw t]
    ring
  intro h
  have H := (weakEquation_iff ha).mp h
  refine ⟨H.adapted,H.cadlag,H.nonneg,H.predictable,H.represents,fun φ hf hk => ?_⟩
  obtain ⟨I,_,hi,he⟩ := H.equation φ ⟨hf,hk⟩
  exact ⟨I,fun t => (integral_iff R).mpr (hi t),he⟩

theorem initial (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : Solution a P 𝓕 N μ X v) : ∀ᵐ w ∂P, X 0 w = μ :=
  ((weakEquation_iff ha).mp ((solution_iff (bundle hn) ha).mp h)).initial

theorem variational (ha : a ∈ Ioo (1:ℝ) 2) :
    (∃! F, Profile a F) ∧ IsLeast (energies a) (Λ a) :=
  ⟨StableHeat.Statement.profile_unique ha,StableHeat.Statement.attainment ha⟩

theorem enclosure :
    1 < Λ 1.91668358684080516 ∧ Λ 1.91668358684080517 < 1 :=
  ⟨StableHeat.Statement.certificate.1,StableHeat.Statement.certificate.2.1⟩

theorem existence : Existence := by
  intro a ha μ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,v,h⟩ := StableHeat.Statement.exists_solution ha μ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,v,noise R,(solution_iff R ha).mpr h⟩

/-- The analytic estimates in Section 2 are proved for this equivalent
solution notion, with the time variable extended by constancy below zero. -/
theorem dynamics_iff (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2) :
    Solution a P 𝓕 N μ X v ↔ StableHeat.SPDE.Solution (bundle hn).extend.toNoise μ
      (fun r => X r.toNNReal) (fun r => v r.toNNReal) :=
  (solution_iff (bundle hn) ha).trans
    ((weakEquation_iff ha).trans (solves_iff.trans (StableHeat.Paper.weakSolution_iff ha)))

/-- The positive ground state used to test a pair of solutions exists. -/
theorem ground (ha : a ∈ Ioo (1:ℝ) 2) : Nonempty (StableHeat.Geometric.Ground a) :=
  StableHeat.Lambda_ground ha

/-- Sharpness in both directions, for each individual initial measure. -/
theorem classification (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (Unique.{0} a μ ↔ 1 ≤ Λ a ∨ μ = 0) ∧
    (Separated a μ ↔ Λ a < 1 ∧ μ ≠ 0) := by
  have h := StableHeat.Statement.classification ha μ
  refine ⟨Iff.trans ?_ h.1,Iff.trans ?_ h.2⟩
  · constructor
    · intro hu Ω m P hP 𝓕 R X Y v w hx hy
      exact hu P 𝓕 R.N (noise R) X Y v w ((solution_iff R ha).mpr hx)
        ((solution_iff R ha).mpr hy)
    intro hu Ω m P hP 𝓕 N hn X Y v w hx hy
    exact hu (bundle hn) ((solution_iff (bundle hn) ha).mp hx)
      ((solution_iff (bundle hn) ha).mp hy)
  constructor
  · rintro ⟨Ω,m,P,hP,𝓕,N,X,Y,v,w,hn,hx,hy,hg⟩
    exact ⟨Ω,m,P,hP,𝓕,bundle hn,X,Y,v,w,(solution_iff (bundle hn) ha).mp hx,
      (solution_iff (bundle hn) ha).mp hy,hg⟩
  rintro ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,hg⟩
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,hg⟩

/-- A separated pair can have exactly the same path law. -/
theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : Λ a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
      (X Y : Path Ω) (v w : Density Ω),
      IsNoise a P 𝓕 N ∧ Solution a P 𝓕 N μ X v ∧ Solution a P 𝓕 N μ Y w ∧
      P.map (fun z t => X t z) = P.map (fun z t => Y t z) ∧
      0 < ∫ s in Icc (1:ℝ) 3, P.real {z | X s.toNNReal z ≠ Y s.toNNReal z} := by
  obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,he,hg,_⟩ := StableHeat.Statement.separation ha hl hμ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,he,hg⟩

theorem main : Theorem12.{u} := by
  obtain ⟨hc,hs,c,ha,he,hu,hl,hr,hi,hii,hz⟩ := StableHeat.Statement.main.{u}
  refine ⟨hc,hs,c,ha,he,hu,hl,hr,?_,?_,?_⟩
  · intro a h1 h2 μ Ω m P hP 𝓕 N hn X Y v w hx hy
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨h1,h2.trans_lt ha.2⟩
    exact hi a h1 h2 μ (bundle hn) ((solution_iff (bundle hn) h).mp hx)
      ((solution_iff (bundle hn) h).mp hy)
  · intro a h1 h2 μ hm
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨ha.1.trans h1,h2⟩
    obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,hs'⟩ := hii a h1 h2 μ hm
    exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R h).mpr hx,
      (solution_iff R h).mpr hy,hs'⟩
  intro a h Ω m P hP 𝓕 N hn
  obtain ⟨h₀,h'⟩ := hz a h (bundle hn)
  exact ⟨(solution_iff (bundle hn) h).mpr h₀,fun _ _ hx =>
    h' ((solution_iff (bundle hn) h).mp hx)⟩

#print axioms Manuscript.noise
#print axioms Manuscript.integral_iff
#print axioms Manuscript.solution_iff
#print axioms Manuscript.initial
#print axioms Manuscript.variational
#print axioms Manuscript.enclosure
#print axioms Manuscript.existence
#print axioms Manuscript.dynamics_iff
#print axioms Manuscript.ground
#print axioms Manuscript.classification
#print axioms Manuscript.separation
#print axioms Manuscript.main

end Manuscript

