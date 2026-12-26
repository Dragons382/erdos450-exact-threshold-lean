module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

open scoped BigOperators
open Finset

namespace Erdos450

/-! Original DeepMind definitions. -/

def HasMediumDivisor (n m : ℕ) : Prop :=
  ∃ d : ℕ, n < d ∧ d < 2 * n ∧ d ∣ m

open scoped Classical in
noncomputable def localCount (n x y : ℕ) : ℕ :=
  ((Finset.Ioo x (x + y)).filter
    (HasMediumDivisor n)).card

def UniformlySparse (ε : ℝ) (n y : ℕ) : Prop :=
  ∀ x : ℕ,
    (localCount n x y : ℝ) ≤ ε * (y : ℝ)

noncomputable def windowThreshold
    (ε : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ y : {y : ℕ //
    ∀ z ≥ y, UniformlySparse ε n z},
    (y.1 : ℕ∞)

/-! SECTION I: Periodicity. -/

def period (n : ℕ) : ℕ :=
  (2 * n).factorial

lemma period_pos (n : ℕ) :
    0 < period n := by
  exact Nat.factorial_pos _

theorem medium_period (n m : ℕ) :
    HasMediumDivisor n (m + period n) ↔
      HasMediumDivisor n m := by
  constructor
  · rintro ⟨d, h₁, h₂, hd⟩
    have hp : d ∣ period n := by
      unfold period
      exact Nat.dvd_factorial (by omega) (by omega)
    refine ⟨d, h₁, h₂, ?_⟩
    have hs := Nat.dvd_sub hd hp
    simpa using hs
  · rintro ⟨d, h₁, h₂, hd⟩
    have hp : d ∣ period n := by
      unfold period
      exact Nat.dvd_factorial (by omega) (by omega)
    exact ⟨d, h₁, h₂, Nat.dvd_add hd hp⟩

noncomputable def mark (n m : ℕ) : ℕ := by
  classical
  exact if HasMediumDivisor n m then 1 else 0

lemma mark_period (n m : ℕ) :
    mark n (m + period n) = mark n m := by
  classical
  unfold mark
  rw [medium_period]

noncomputable def scan (n x l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, mark n (x + i + 1)

lemma scan_zero (n x : ℕ) :
    scan n x 0 = 0 := by
  simp [scan]

lemma scan_one (n x : ℕ) :
    scan n x 1 = mark n (x + 1) := by
  simp [scan]

lemma scan_succ (n x l : ℕ) :
    scan n x (l + 1) =
      scan n x l + mark n (x + l + 1) := by
  simp only [scan, Finset.sum_range_succ]

lemma scan_add (n x a b : ℕ) :
    scan n x (a + b) =
      scan n x a + scan n (x + a) b := by
  induction b with
  | zero =>
    simp [scan]
  | succ b ih =>
    have h₁ := scan_succ n x (a + b)
    have h₂ := scan_succ n (x + a) b
    have harg :
        x + (a + b) + 1 =
          (x + a) + b + 1 := by omega
    rw [harg, ih] at h₁
    change scan n x (a + b + 1) =
      scan n x a + scan n (x + a) (b + 1)
    omega

lemma scan_period (n x l : ℕ) :
    scan n (x + period n) l = scan n x l := by
  unfold scan
  apply Finset.sum_congr rfl
  intro i hi
  rw [show x + period n + i + 1 =
    (x + i + 1) + period n by omega]
  rw [mark_period]

lemma scan_shift (n x l q : ℕ) :
    scan n (x + q * period n) l =
      scan n x l := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      scan_period, ih]

lemma scan_reduce (n x l : ℕ) :
    scan n x l =
      scan n (x % period n) l := by
  have h := scan_shift n (x % period n) l
    (x / period n)
  rw [Nat.mul_comm (x / period n) (period n),
    Nat.mod_add_div] at h
  exact h

/-! SECTION II: Exact counting of complete periods. -/

noncomputable def cycleCount (n : ℕ) : ℕ :=
  scan n 0 (period n)

theorem scan_full (n x : ℕ) :
    scan n x (period n) = cycleCount n := by
  induction x with
  | zero =>
    rfl
  | succ x ih =>
    have h₁ := scan_add n x 1 (period n)
    have h₂ := scan_add n x (period n) 1
    rw [scan_one] at h₁ h₂
    rw [show 1 + period n =
      period n + 1 by omega] at h₁
    have hm :
        mark n (x + period n + 1) =
          mark n (x + 1) := by
      rw [show x + period n + 1 =
        (x + 1) + period n by omega]
      exact mark_period n (x + 1)
    rw [hm, ih] at h₂
    change scan n (x + 1) (period n) =
      cycleCount n
    omega

lemma scan_blocks (n x q : ℕ) :
    scan n x (q * period n) =
      q * cycleCount n := by
  induction q with
  | zero =>
    simp [scan]
  | succ q ih =>
    simp only [Nat.succ_mul]
    rw [scan_add, scan_full, ih]

/-! SECTION III: Bridge to DeepMind's open intervals. -/

theorem localCount_eq_scan (n x y : ℕ) :
    localCount n x y =
      scan n x (y - 1) := by
  classical
  have hcard :
      ((Finset.Ioo x (x + y)).filter
        (HasMediumDivisor n)).card =
      ((Finset.range (y - 1)).filter
        (fun i => HasMediumDivisor n
          (x + i + 1))).card := by
    apply Finset.card_bij'
      (fun a _ => a - x - 1)
      (fun i _ => x + i + 1)
    · intro a ha
      simp only [Finset.mem_filter,
        Finset.mem_Ioo, Finset.mem_range] at ha ⊢
      refine ⟨by omega, ?_⟩
      rw [show x + (a - x - 1) + 1 =
        a by omega]
      exact ha.2
    · intro i hi
      simp only [Finset.mem_filter,
        Finset.mem_range, Finset.mem_Ioo] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro a ha
      simp only [Finset.mem_filter,
        Finset.mem_Ioo] at ha
      omega
    · intro i hi
      omega
  unfold localCount
  rw [hcard]
  unfold scan mark
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-! SECTION IV: Linear excess identity. -/

noncomputable def slope (ε : ℝ) (n : ℕ) : ℝ :=
  ε * (period n : ℝ) - (cycleCount n : ℝ)

noncomputable def residual
    (ε : ℝ) (n x r : ℕ) : ℝ :=
  (scan n x r : ℝ) - ε * ((r : ℝ) + 1)

theorem violation_iff
    (ε : ℝ) (n x q r : ℕ) :
    ε * ((q * period n + r + 1 : ℕ) : ℝ) <
      (localCount n x
        (q * period n + r + 1) : ℝ) ↔
    (q : ℝ) * slope ε n <
      residual ε n x r := by
  rw [localCount_eq_scan]
  rw [show q * period n + r + 1 - 1 =
    q * period n + r by omega]
  rw [scan_add, scan_blocks, scan_shift]
  unfold slope residual
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

/-! SECTION V: Explicit ceiling solution to the
    linear violation inequality.

    No reference to windowThreshold occurs here.
-/

noncomputable def residueCap
    (P r : ℕ) (g d : ℝ) : ℕ∞ :=
  if g < 0 then ⊤
  else if g = 0 then
    if 0 < d then ⊤ else 0
  else if 0 < d then
    ((P * (⌈d / g⌉₊ - 1) + r + 2 : ℕ) : ℕ∞)
  else 0

theorem residueCap_spec
    (P r t : ℕ) (g d : ℝ)
    (hP : 0 < P) :
    residueCap P r g d ≤ (t : ℕ∞) ↔
      ∀ q : ℕ,
        (q : ℝ) * g < d →
        q * P + r + 1 < t := by
  have hP₁ : 1 ≤ P := by omega
  by_cases hg : g < 0
  · let q : ℕ := t + ⌈(-d) / (-g)⌉₊ + 1
    have hceil := Nat.le_ceil ((-d) / (-g))
    have hlarge : (-d) / (-g) < (q : ℝ) := by
      dsimp [q]
      push_cast
      linarith
    have hbad₀ :=
      (div_lt_iff₀ (neg_pos.mpr hg)).mp hlarge
    have hbad : (q : ℝ) * g < d := by
      nlinarith only [hbad₀]
    have hqt : t ≤ q := by
      dsimp [q]
      omega
    have hmul : q ≤ q * P := by
      simpa using Nat.mul_le_mul_left q hP₁
    have hf :
        ¬ (∀ k : ℕ,
          (k : ℝ) * g < d →
            k * P + r + 1 < t) := by
      intro h
      have hh := h q hbad
      omega
    simp [residueCap, hg, hf]
  · by_cases hz : g = 0
    · by_cases hd : 0 < d
      · have hmul : t ≤ t * P := by
          simpa using Nat.mul_le_mul_left t hP₁
        have hf :
            ¬ (∀ q : ℕ,
              (q : ℝ) * g < d →
                q * P + r + 1 < t) := by
          intro h
          have hh := h t (by simpa [hz] using hd)
          omega
        simp [residueCap, hg, hz, hd]
        exact ⟨t, by omega⟩
      · simp [residueCap, hg, hz, hd]
    · have hp : 0 < g := by
        rcases lt_trichotomy g 0 with h | h | h
        · exact False.elim (hg h)
        · exact False.elim (hz h)
        · exact h
      by_cases hd : 0 < d
      · have hc : 1 ≤ ⌈d / g⌉₊ :=
          Nat.one_le_ceil_iff.mpr (div_pos hd hp)
        have hchar (q : ℕ) :
            (q : ℝ) * g < d ↔
              q ≤ ⌈d / g⌉₊ - 1 := by
          calc
            (q : ℝ) * g < d ↔
                (q : ℝ) < d / g :=
              (lt_div_iff₀ hp).symm
            _ ↔ q + 1 ≤ ⌈d / g⌉₊ :=
              Nat.add_one_le_ceil_iff.symm
            _ ↔ q ≤ ⌈d / g⌉₊ - 1 := by omega
        simp only [residueCap,
          if_neg hg, if_neg hz, if_pos hd]
        constructor
        · intro h q hq
          have ht :
              P * (⌈d / g⌉₊ - 1) + r + 2 ≤ t := by
            exact_mod_cast h
          have hm := Nat.mul_le_mul_right P
            ((hchar q).mp hq)
          rw [Nat.mul_comm (⌈d / g⌉₊ - 1) P] at hm
          omega
        · intro h
          have hh := h (⌈d / g⌉₊ - 1)
            ((hchar _).mpr le_rfl)
          have hmul :
              P * (⌈d / g⌉₊ - 1) =
                (⌈d / g⌉₊ - 1) * P :=
            Nat.mul_comm _ _
          have ht :
              P * (⌈d / g⌉₊ - 1) + r + 2 ≤ t := by
            rw [hmul]
            omega
          exact_mod_cast ht
      · have hf :
            ∀ q : ℕ,
              (q : ℝ) * g < d →
                q * P + r + 1 < t := by
          intro q h
          have hn : 0 ≤ (q : ℝ) * g :=
            mul_nonneg (Nat.cast_nonneg _) hp.le
          exfalso
          linarith
        simp only [residueCap, if_neg hg,
          if_neg hz, if_neg hd, zero_le, true_iff]
        exact hf

/-! SECTION VI: Independent finite formula. -/

noncomputable def entry
    (ε : ℝ) (n : ℕ)
    (i r : Fin (period n)) : ℕ∞ :=
  residueCap (period n) r.val
    (slope ε n) (residual ε n i.val r.val)

noncomputable def erdos_450.answer
    (ε : ℝ) (n : ℕ) : ℕ∞ :=
  ⨆ i : Fin (period n),
    ⨆ r : Fin (period n),
      entry ε n i r

/-! SECTION VII: Universal correctness of the answer. -/

theorem answer_spec (ε : ℝ) (n t : ℕ) :
    erdos_450.answer ε n ≤ (t : ℕ∞) ↔
      ∀ y ≥ t, UniformlySparse ε n y := by
  constructor
  · intro h y hy x
    by_contra hbad
    have hypos : 0 < y := by
      by_contra hn
      have hyz : y = 0 := by omega
      subst y
      simp [localCount_eq_scan, scan] at hbad

    let q : ℕ := (y - 1) / period n

    let r : Fin (period n) :=
      ⟨(y - 1) % period n,
        Nat.mod_lt _ (period_pos n)⟩

    let i : Fin (period n) :=
      ⟨x % period n,
        Nat.mod_lt _ (period_pos n)⟩

    have hdiv :
        r.val + period n * q = y - 1 :=
      Nat.mod_add_div (y - 1) (period n)

    rw [Nat.mul_comm (period n) q] at hdiv

    have hyform :
        y = q * period n + r.val + 1 := by
      omega

    have htrans :
        localCount n x y =
          localCount n i.val y := by
      calc
        localCount n x y =
            scan n x (y - 1) :=
          localCount_eq_scan n x y
        _ = scan n i.val (y - 1) :=
          scan_reduce n x (y - 1)
        _ = localCount n i.val y :=
          (localCount_eq_scan n i.val y).symm

    have hcap : entry ε n i r ≤ (t : ℕ∞) := by
      calc
        entry ε n i r ≤
            ⨆ j : Fin (period n), entry ε n i j :=
          le_iSup _ r
        _ ≤ erdos_450.answer ε n :=
          le_iSup
            (fun j : Fin (period n) =>
              ⨆ k : Fin (period n), entry ε n j k) i
        _ ≤ (t : ℕ∞) := h

    change residueCap (period n) r.val
      (slope ε n)
      (residual ε n i.val r.val) ≤
      (t : ℕ∞) at hcap

    have hv :
        (q : ℝ) * slope ε n <
          residual ε n i.val r.val := by
      apply (violation_iff ε n i.val q r.val).mp
      rw [← hyform, ← htrans]
      exact lt_of_not_ge hbad

    have hshort :=
      (residueCap_spec (period n) r.val t
        (slope ε n)
        (residual ε n i.val r.val)
        (period_pos n)).mp hcap q hv

    omega

  · intro h
    unfold erdos_450.answer
    apply iSup_le
    intro i
    apply iSup_le
    intro r

    change residueCap (period n) r.val
      (slope ε n)
      (residual ε n i.val r.val) ≤ (t : ℕ∞)

    apply (residueCap_spec (period n) r.val t
      (slope ε n)
      (residual ε n i.val r.val)
      (period_pos n)).mpr

    intro q hq
    by_contra hn

    have ht :
        t ≤ q * period n + r.val + 1 := by
      omega

    have hs :=
      h (q * period n + r.val + 1) ht i.val

    have hv :=
      (violation_iff ε n i.val q r.val).mpr hq

    exact (not_lt_of_ge hs) hv

/-! SECTION VIII: Exact DeepMind headline theorem.

    Same namespace, theorem name, hypotheses
    and conclusion as Formal Conjectures #450.
-/

theorem erdos_450 (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    windowThreshold ε n =
      erdos_450.answer ε n := by
  apply le_antisymm
  · by_cases h : erdos_450.answer ε n = ⊤
    · rw [h]
      exact le_top
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp h
      have hs :=
        (answer_spec ε n t).mp
          (by rw [ht])
      calc
        windowThreshold ε n ≤ (t : ℕ∞) := by
          unfold windowThreshold
          let w : {y : ℕ //
            ∀ z ≥ y, UniformlySparse ε n z} :=
              ⟨t, hs⟩
          exact iInf_le
            (fun y : {y : ℕ //
              ∀ z ≥ y, UniformlySparse ε n z} =>
                (y.val : ℕ∞)) w
        _ = erdos_450.answer ε n := ht
  · unfold windowThreshold
    apply le_iInf
    intro t
    exact (answer_spec ε n t.val).mpr t.property

end Erdos450

#print axioms Erdos450.medium_period
#print axioms Erdos450.scan_full
#print axioms Erdos450.localCount_eq_scan
#print axioms Erdos450.violation_iff
#print axioms Erdos450.residueCap_spec
#print axioms Erdos450.answer_spec
#print axioms Erdos450.erdos_450

