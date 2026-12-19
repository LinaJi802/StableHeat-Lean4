import checks.RecordedEquation

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}

open TopologicalSpace

/-- Simultaneous compact-open approximation of the test function and its
Laplacian, with a common global bound on both coordinates. -/
abbrev Block (k : ℕ) := {p : C(ℝ,ℝ) × C(ℝ,ℝ) //
  Test p.1 ∧ (p.2 : ℝ → ℝ) = lap p.1 ∧
    (∀ y, |p.1 y| ≤ (k:ℝ)) ∧ ∀ y, |p.2 y| ≤ (k:ℝ)}

instance (k : ℕ) : SecondCountableTopology (Block k) :=
  (IsEmbedding.subtypeVal (p := _)).secondCountableTopology

instance (k : ℕ) : Nonempty (Block k) := by
  have ht : Test (fun _ => 0) := ⟨contDiff_const,HasCompactSupport.zero⟩
  exact ⟨⟨(0,0),ht,by ext; simp [lap],by simp,by simp⟩⟩

def probe (k n : ℕ) : ℝ → ℝ := (denseSeq (Block k) n).val.1

lemma probe_test (k n) : Test (probe k n) := (denseSeq (Block k) n).2.1

lemma probe_bound (k n) : (∀ y, |probe k n y| ≤ (k:ℝ)) ∧
    ∀ y, |lap (probe k n) y| ≤ (k:ℝ) := by
  let p := denseSeq (Block k) n
  refine ⟨p.2.2.2.1,?_⟩
  change ∀ y, |lap p.1.1 y| ≤ (k:ℝ)
  rw [←p.2.2.1]
  exact p.2.2.2.2

lemma probe_limit (hf : Test f) : ∃ (k : ℕ) (u : ℕ → ℕ),
    (∀ y, Tendsto (fun n => probe k (u n) y) atTop (𝓝 (f y))) ∧
    ∀ y, Tendsto (fun n => lap (probe k (u n)) y) atTop (𝓝 (lap f y)) := by
  obtain ⟨A,hA⟩ := hf.smooth.bb.bound
  obtain ⟨B,_,hB⟩ := hf.lap_bound
  obtain ⟨k,hk⟩ := exists_nat_gt (max A B)
  let p : Block k := ⟨(⟨f,hf.1.continuous⟩,⟨lap f,hf.lap_continuous⟩),hf,rfl,
    fun y => (hA y).trans ((le_max_left _ _).trans hk.le),
    fun y => (hB y).trans ((le_max_right _ _).trans hk.le)⟩
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (Block k) p)
  choose u hu using hv
  have he : Tendsto (fun n => denseSeq (Block k) (u n)) atTop (𝓝 p) := by
    simpa only [hu] using hl
  refine ⟨k,u,fun y => ?_,fun y => ?_⟩
  · exact (((continuous_subtypeVal (p := _) : Continuous (Subtype.val : Block k →
      C(ℝ,ℝ) × C(ℝ,ℝ))).fst.eval_const y).tendsto p).comp he
  have h : Continuous (fun z : Block k => z.1.2 y) := continuous_subtypeVal.snd.eval_const y
  have hh := (h.tendsto p).comp he
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  exact congrFun (denseSeq (Block k) (u n)).2.2.1 y

end StableHeat.Restart

#print axioms StableHeat.Restart.probe_test
#print axioms StableHeat.Restart.probe_bound
#print axioms StableHeat.Restart.probe_limit

