import StableHeat.Cert.BoxProof

/-!
# Soundness of the finite arithmetic tests in Proposition 2.14
The only computation hypotheses of this file are two closed Boolean
equalities. Their proofs by kernel reduction are in Cert/Kernel.lean.
-/
noncomputable section
namespace StableHeat.Cert
open Set

def wLo : ℝ := 7974490053875741658705 / 10^22
def wHi : ℝ := 79744900538757415204 / 10^20

lemma rep_lower : Represents aMinus lower := by
  constructor <;> norm_num [lower,scale,aMinus]
lemma rep_upper : Represents aPlus upper := by
  constructor <;> norm_num [upper,scale,aPlus]
lemma rep_wMinus : (wMinus:ℝ) = wLo * scale := by norm_num [wMinus,wLo,scale]
lemma rep_wPlus : (wPlus:ℝ) = wHi * scale := by norm_num [wPlus,wHi,scale]

lemma raw_positive {d : Box} {y : Vec} (hy : d.Holds y) (hd : 99988*10^71 < d.g.lo) :
    99988 / 100000 < y 2 := by
  have e : ((99988:ℝ) / 100000)*scale = ((99988*10^71 : ℤ):ℝ) := by norm_num [scale]
  apply lt_of_mul_lt_mul_right _ scale_pos_real.le
  rw [e]
  exact lt_of_lt_of_le (Int.cast_lt.mpr hd) (hy 2).1

lemma real_rounded {e : I} {x : ℝ} {l r : ℤ}
    (hx : e.Holds x) (h : rounded e l r = true) :
    x ∈ Icc ((l:ℝ)/10^6) ((r:ℝ)/10^6) := by
  simp only [rounded,Bool.and_eq_true,decide_eq_true_eq] at h
  have help (t : ℤ) : ((t:ℝ)/10^6)*scale = ((t*10^70:ℤ):ℝ) := by
    rw [Int.cast_mul]
    norm_num [scale]
    ring
  constructor
  · rw [← mul_le_mul_iff_left₀ scale_pos_real,help]
    exact (Int.cast_le.mpr h.1).trans hx.1
  · rw [← mul_le_mul_iff_left₀ scale_pos_real,help]
    exact hx.2.trans (Int.cast_le.mpr h.2)

variable {A W : ℤ} {a w : ℝ} {b : Bool}

theorem run_sound (ha : Represents A a) (hw : (W:ℝ) = w * scale) (P : Curve a w)
    {n : ℕ} (hn : n ≤ 500) {z : Box} (h : run A b W n = some z) :
    z.Holds (P.y (timeAt n)) ∧
    ∀ t ∈ Icc (0:ℝ) (timeAt n), n ≠ 0 →
      ‖P.y t‖ < cutoff ∧ (b = true → 99988 / 100000 < P.y t 2) := by
  induction n generalizing z with
  | zero =>
    simp only [run,Option.some.injEq] at h
    subst z
    refine ⟨?_,by simp⟩
    rw [time_zero,P.init]
    exact Box.init_holds hw
  | succ n ih =>
    rw [run] at h
    cases eq : run A b W n with
    | none => simp [eq] at h
    | some y =>
      let d := proposed A n y
      have test : ok A b n y d = true := by
        by_contra hf
        simp [eq, show ok A b n y (proposed A n y) = false from Bool.eq_false_iff.mpr hf] at h
      have he : nextBox A n y d = z := by
        simpa [eq,show ok A b n y (proposed A n y) = true from test] using h
      obtain ⟨hy,hpast⟩ := ih (by omega) eq
      have h₀ : 0 ≤ timeAt n := by simpa only [time_zero] using time_mono (Nat.zero_le n)
      have h₁ : timeAt (n+1) ≤ 10 := by simpa only [time_final] using time_mono hn
      have ht : Icc (timeAt n) (timeAt (n+1)) ⊆ window :=
        (Icc_subset_Icc h₀ h₁).trans covers
      simp only [ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at test
      obtain ⟨⟨hc,hfit⟩,hg⟩ := test
      have hd := P.whole_slab ha ht hy hc hfit
      refine ⟨he ▸ P.nextBox_holds ha 33 ht hy hd hc, ?_⟩
      intro t ht' _
      rcases lt_or_ge t (timeAt n) with hprev | hcur
      · exact hpast t ⟨ht'.1,hprev.le⟩ (by
          rintro rfl; rw [time_zero] at hprev; exact hprev.not_ge ht'.1)
      have inside := hd t ⟨hcur,ht'.2⟩
      exact ⟨inside.norm_lt hc,fun hb =>
        raw_positive inside (hg.resolve_left (by simp [hb]))⟩

theorem shot_of_checked (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    {test : Box → Bool} (h : (run A b W 500).any test = true) :
    ∃ (S : Shot a w) (z : Box), test z = true ∧
      z.Holds ![S.w 10,S.u 10,S.g 10,S.v 10] ∧
      (b = true → ∀ t ∈ Icc (0:ℝ) 10, 99988 / 100000 < S.g t) := by
  obtain ⟨P⟩ := exists_curve a w
  cases e : run A b W 500 with
  | none => simp [e] at h
  | some z =>
    have hz : test z = true := by simpa [e] using h
    obtain ⟨hy,hs⟩ := run_sound ha hw P le_rfl e
    rw [time_final] at hy hs
    let S := P.shot (fun t ht => (hs t ht (by decide)).1)
    refine ⟨S,z,hz,?_, fun hb t ht => (hs t ht (by decide)).2 hb⟩
    have e' : ![S.w 10,S.u 10,S.g 10,S.v 10] = P.y 10 := by ext i; fin_cases i <;> rfl
    rwa [e']

def TableMinus (S : Shot lower wLo) : Prop :=
  S.u 10 ∈ Icc ((-135979:ℝ)/10^6) ((-135978:ℝ)/10^6) ∧
  S.g 10 ∈ Icc ((605868568:ℝ)/10^6) ((605868569:ℝ)/10^6) ∧
  S.v 10 ∈ Icc ((4790308003:ℝ)/10^6) ((4790308004:ℝ)/10^6) ∧
  ∀ t ∈ Icc (0:ℝ) 10, 99988 / 100000 < S.g t

def TablePlus (S : Shot upper wHi) : Prop :=
  S.u 10 ∈ Icc ((6144829:ℝ)/10^6) ((6144830:ℝ)/10^6) ∧
  S.g 10 ∈ Icc ((-110234903:ℝ)/10^6) ((-110234902:ℝ)/10^6) ∧
  S.v 10 ∈ Icc ((-2146416345:ℝ)/10^6) ((-2146416344:ℝ)/10^6)

theorem table_minus_of_check (h : verifyLower = true) :
    ∃ S : Shot lower wLo, TableMinus S := by
  obtain ⟨S,z,hz,hy,hg⟩ := shot_of_checked rep_lower rep_wMinus (b := true)
    (test := lowerTest) h
  simp only [lowerTest,Bool.and_eq_true] at hz
  refine ⟨S, ?_, ?_, ?_, hg rfl⟩
  · simpa using (real_rounded (hy 1) hz.1.1)
  · simpa using (real_rounded (hy 2) hz.1.2)
  · simpa using (real_rounded (hy 3) hz.2)

theorem table_plus_of_check (h : verifyUpper = true) :
    ∃ S : Shot upper wHi, TablePlus S := by
  obtain ⟨S,z,hz,hy,_⟩ := shot_of_checked rep_upper rep_wPlus (b := false)
    (test := upperTest) h
  simp only [upperTest,Bool.and_eq_true] at hz
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa using (real_rounded (hy 1) hz.1.1)
  · simpa using (real_rounded (hy 2) hz.1.2)
  · simpa using (real_rounded (hy 3) hz.2)

theorem TableMinus.good {S : Shot lower wLo} (h : TableMinus S) : S.GoodLower := by
  exact ⟨by linarith [h.1.2],fun t ht => by linarith [h.2.2.2 t ht],
    by linarith [h.2.1.2,h.2.2.1.1]⟩

theorem TablePlus.good {S : Shot upper wHi} (h : TablePlus S) : S.GoodUpper :=
  ⟨by linarith [h.1.1],by linarith [h.2.1.2]⟩

end StableHeat.Cert
