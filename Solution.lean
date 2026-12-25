module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify

@[expose] public section

open scoped Finset

namespace Green76

/--
`HitsRichRectangles k A A'` says that every closed axis-parallel rectangle that contains at least
$k$ points of $A$ also contains a point of $A'$.

For $a = (a_1, a_2)$ and $b = (b_1, b_2)$, `Set.Icc a b` is the rectangle
$[a_1, b_1] \times [a_2, b_2]$. It is empty if $a_1 > b_1$ or $a_2 > b_2$, and it can be a segment
or a point.
-/
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc a b} → ∃ p ∈ A', p ∈ Set.Icc a b

section Proof

open scoped Classical

private def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- Binary integer value of a `T`-bit string (most significant bit at index `0`). -/
private def binVal (T : ℕ) (b : Fin T → Bool) : ℕ :=
  ∑ s : Fin T, bitNat (b s) * 2 ^ (T - 1 - s.1)

/-- Prefix value of the first `t` bits of a `T`-bit number. -/
private def prefVal (T t : ℕ) (w : Fin t → Bool) : ℕ :=
  ∑ s : Fin t, bitNat (w s) * 2 ^ (T - 1 - s.1)

/-- Upper bound on the sum of powers of `2` strictly below `2 ^ m`. -/
private lemma sum_pow_two_lt (m : ℕ) :
    ∀ (f : ℕ → Bool), (∑ j ∈ Finset.range m, bitNat (f j) * 2 ^ j) < 2 ^ m := by
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih f
    have h2 : bitNat (f m) ≤ 1 := by cases f m <;> simp [bitNat]
    have h3 : bitNat (f m) * 2 ^ m ≤ 2 ^ m := by simpa using Nat.mul_le_mul_right (2 ^ m) h2
    omega

/-- Sum of `bitNat (b s) * 2 ^ (T - 1 - s.1)` over `s.1 ≥ j` is strictly less than `2 ^ (T - j)`. -/
private lemma tail_sum_lt (T j : ℕ) (hj : j ≤ T) (b : Fin T → Bool) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin T => j ≤ s.1), bitNat (b s) * 2 ^ (T - 1 - s.1))
      < 2 ^ (T - j) := by
  have hbij :
      (∑ s ∈ Finset.univ.filter (fun s : Fin T => j ≤ s.1), bitNat (b s) * 2 ^ (T - 1 - s.1)) =
      ∑ r ∈ Finset.range (T - j),
        bitNat (if hr : T - 1 - r < T then b ⟨T - 1 - r, hr⟩ else false) * 2 ^ r := by
    refine Finset.sum_bij (fun s _ => T - 1 - s.1) ?_ ?_ ?_ ?_
    · intro s hs
      have hjs : j ≤ s.1 := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_range]; omega
    · intro s₁ _ s₂ _ heq
      have := s₁.2; have := s₂.2
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨⟨T - 1 - r, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp only; omega⟩
      · simp only; omega
    · intro s _
      have hs' := s.2
      have hcond : T - 1 - (T - 1 - s.1) < T := by omega
      have heq : (⟨T - 1 - (T - 1 - s.1), hcond⟩ : Fin T) = s := Fin.ext (by simp only; omega)
      simp only [hcond, ↓reduceDIte, heq]
  rw [hbij]
  exact sum_pow_two_lt (T - j) _

/-- Split `binVal T b` at index `j ≤ T`. -/
private lemma binVal_split (T j : ℕ) (hj : j ≤ T) (b : Fin T → Bool) :
    binVal T b =
      (∑ s : Fin j, bitNat (b ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin T => j ≤ s.1), bitNat (b s) * 2 ^ (T - 1 - s.1)) := by
  unfold binVal
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T => s.1 < j)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (s : Fin j) _ => (⟨s.1, by omega⟩ : Fin T)) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin T → ℕ) h)
    · intro s hs
      have hlt : s.1 < j := (Finset.mem_filter.mp hs).2
      exact ⟨⟨s.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

/-- A `T`-bit number lies in `[prefVal T t w, prefVal T t w + 2 ^ (T - 1 - t) - 1]` iff
its first `t` bits match `w` and its `t`-th bit is `false`. -/
private lemma binVal_mem_Icc_iff (T t : ℕ) (ht : t < T) (w : Fin t → Bool) (b : Fin T → Bool) :
    (prefVal T t w ≤ binVal T b ∧ binVal T b ≤ prefVal T t w + 2 ^ (T - 1 - t) - 1) ↔
      ((∀ s : Fin t, b ⟨s.1, by omega⟩ = w s) ∧ b ⟨t, ht⟩ = false) := by
  have hpow_pos : 1 ≤ 2 ^ (T - 1 - t) := Nat.one_le_pow _ _ (by decide)
  constructor
  · rintro ⟨hlo, hhi⟩
    let w' : Fin (t + 1) → Bool := fun s =>
      if hs : s.1 < t then w ⟨s.1, hs⟩ else false
    have hpref_w' : prefVal T (t + 1) w' = prefVal T t w := by
      unfold prefVal
      rw [Fin.sum_univ_castSucc]
      have hlast : bitNat (w' (Fin.last t)) * 2 ^ (T - 1 - (Fin.last t).1) = 0 := by
        simp [w', bitNat]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [w', s.2]
    have hall : ∀ s : Fin (t + 1), b ⟨s.1, by omega⟩ = w' s := by
      by_contra hne
      push Not at hne
      have hex : ∃ j : ℕ, ∃ hj : j < t + 1, b ⟨j, by omega⟩ ≠ w' ⟨j, hj⟩ := by
        obtain ⟨s, hs⟩ := hne; exact ⟨s.1, s.2, hs⟩
      have hmin_ex : ∃ j, ∃ (hj : j < t + 1), b ⟨j, by omega⟩ ≠ w' ⟨j, hj⟩ ∧
          ∀ s : Fin j, b ⟨s.1, by omega⟩ = w' ⟨s.1, by omega⟩ := by
        refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun s => ?_⟩
        have hfind_lt : Nat.find hex < t + 1 := (Nat.find_spec hex).1
        by_contra h
        exact Nat.find_min hex s.2 ⟨by omega, h⟩
      obtain ⟨j, hj, hdiff, hagree⟩ := hmin_ex
      let ext_w' : Fin T → Bool := fun s => if hs : s.1 < t + 1 then w' ⟨s.1, hs⟩ else false
      have hbin_ext : binVal T ext_w' = prefVal T (t + 1) w' := by
        rw [binVal_split T (t + 1) (by omega) ext_w']
        have htail0 :
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => t + 1 ≤ s.1),
              bitNat (ext_w' s) * 2 ^ (T - 1 - s.1) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hge : t + 1 ≤ s.1 := (Finset.mem_filter.mp hs).2
          have hnot : ¬ s.1 < t + 1 := by omega
          simp [ext_w', hnot, bitNat]
        rw [htail0, add_zero]
        unfold prefVal
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [ext_w', s.2]
      have hpref_eq :
          (∑ s : Fin j, bitNat (b ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) =
          (∑ s : Fin j, bitNat (ext_w' ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hlt : s.1 < t + 1 := by omega
        simp only [ext_w', hlt, ↓reduceDIte, hagree s]
      have hsplit_b1 := binVal_split T (j + 1) (by omega) b
      have hsplit_w1 := binVal_split T (j + 1) (by omega) ext_w'
      rw [hbin_ext, hpref_w'] at hsplit_w1
      have hsum_b1 :
          (∑ s : Fin (j + 1), bitNat (b ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) =
          (∑ s : Fin j, bitNat (b ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) +
            bitNat (b ⟨j, by omega⟩) * 2 ^ (T - 1 - j) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hsum_w1 :
          (∑ s : Fin (j + 1), bitNat (ext_w' ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) =
          (∑ s : Fin j, bitNat (ext_w' ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) +
            bitNat (w' ⟨j, hj⟩) * 2 ^ (T - 1 - j) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ext_w', hj, ↓reduceDIte]
      have htail_b := tail_sum_lt T (j + 1) (by omega) b
      have htail_w_le :
          (∑ s ∈ Finset.univ.filter (fun s : Fin T => j + 1 ≤ s.1),
            bitNat (ext_w' s) * 2 ^ (T - 1 - s.1)) + 2 ^ (T - 1 - t) ≤ 2 ^ (T - 1 - j) := by
        have hzero_ge_t : ∀ s : Fin T, t ≤ s.1 → ext_w' s = false := by
          intro s hs
          by_cases hlt : s.1 < t + 1
          · have hnot : ¬ s.1 < t := by omega
            simp [ext_w', hlt, w', hnot]
          · simp [ext_w', hlt]
        by_cases hjt : j = t
        · have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => j + 1 ≤ s.1),
              bitNat (ext_w' s) * 2 ^ (T - 1 - s.1) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            have := (Finset.mem_filter.mp hs).2
            rw [hzero_ge_t s (by omega)]; simp [bitNat]
          rw [h0, zero_add, hjt]
        · have hfilt_eq :
              ∑ s ∈ Finset.univ.filter (fun s : Fin T => j + 1 ≤ s.1),
                bitNat (ext_w' s) * 2 ^ (T - 1 - s.1) =
              (∑ r ∈ Finset.range (t - (j + 1)),
                bitNat (if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false) * 2 ^ r) *
                2 ^ (T - t) := by
            rw [Finset.sum_mul]
            have hsub :
                ∑ s ∈ Finset.univ.filter (fun s : Fin T => j + 1 ≤ s.1),
                  bitNat (ext_w' s) * 2 ^ (T - 1 - s.1) =
                ∑ s ∈ Finset.univ.filter (fun s : Fin T => j + 1 ≤ s.1 ∧ s.1 < t),
                  bitNat (ext_w' s) * 2 ^ (T - 1 - s.1) := by
              symm
              refine Finset.sum_subset ?_ ?_
              · intro s hs; rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩
              · intro s hs hnot
                rw [Finset.mem_filter] at hs hnot
                have hge : t ≤ s.1 := by
                  by_contra hlt
                  exact hnot ⟨hs.1, hs.2, by omega⟩
                rw [hzero_ge_t s hge]; simp [bitNat]
            rw [hsub]
            refine Finset.sum_bij (fun s _ => t - 1 - s.1) ?_ ?_ ?_ ?_
            · intro s hs
              have h := (Finset.mem_filter.mp hs).2
              rw [Finset.mem_range]; omega
            · intro s₁ hs₁ s₂ hs₂ heq
              have h₁ := (Finset.mem_filter.mp hs₁).2
              have h₂ := (Finset.mem_filter.mp hs₂).2
              exact Fin.ext (by omega)
            · intro r hr
              rw [Finset.mem_range] at hr
              refine ⟨⟨t - 1 - r, by omega⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩
              · simp only; omega
            · intro s hs
              have h := (Finset.mem_filter.mp hs).2
              have hcond : t - 1 - (t - 1 - s.1) < T := by omega
              have heq : (⟨t - 1 - (t - 1 - s.1), hcond⟩ : Fin T) = s := Fin.ext (by simp only; omega)
              have hexp : (t - 1 - s.1) + (T - t) = T - 1 - s.1 := by omega
              simp only [hcond, ↓reduceDIte, heq, mul_assoc, ← pow_add, hexp]
          rw [hfilt_eq]
          have hlt_r := sum_pow_two_lt (t - (j + 1))
            (fun r => if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false)
          have hle_r : (∑ r ∈ Finset.range (t - (j + 1)),
              bitNat (if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false) * 2 ^ r) + 1
              ≤ 2 ^ (t - (j + 1)) := hlt_r
          have hpow_le_t : 2 ^ (T - 1 - t) ≤ 2 ^ (T - t) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          calc
            (∑ r ∈ Finset.range (t - (j + 1)),
                bitNat (if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false) * 2 ^ r) *
                2 ^ (T - t) + 2 ^ (T - 1 - t)
              ≤ (∑ r ∈ Finset.range (t - (j + 1)),
                  bitNat (if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false) * 2 ^ r) *
                  2 ^ (T - t) + 2 ^ (T - t) := Nat.add_le_add_left hpow_le_t _
            _ = ((∑ r ∈ Finset.range (t - (j + 1)),
                  bitNat (if hr : t - 1 - r < T then ext_w' ⟨t - 1 - r, hr⟩ else false) * 2 ^ r) + 1) *
                  2 ^ (T - t) := by ring
            _ ≤ 2 ^ (t - (j + 1)) * 2 ^ (T - t) :=
                Nat.mul_le_mul_right _ hle_r
            _ = 2 ^ (T - 1 - j) := by
                have hexp : (t - (j + 1)) + (T - t) = T - 1 - j := by omega
                rw [← pow_add, hexp]
      have hpow_eq : T - (j + 1) = T - 1 - j := by omega
      rw [hpow_eq] at htail_b
      cases hb : b ⟨j, by omega⟩ <;> cases hw : w' ⟨j, hj⟩
      · exact hdiff (by rw [hb, hw])
      · rw [hb] at hsum_b1; rw [hw] at hsum_w1
        have hbf : bitNat false = 0 := rfl
        have hbt : bitNat true = 1 := rfl
        rw [hbf, zero_mul, add_zero] at hsum_b1
        rw [hbt, one_mul] at hsum_w1
        omega
      · rw [hb] at hsum_b1; rw [hw] at hsum_w1
        have hbf : bitNat false = 0 := rfl
        have hbt : bitNat true = 1 := rfl
        rw [hbt, one_mul] at hsum_b1
        rw [hbf, zero_mul, add_zero] at hsum_w1
        omega
      · exact hdiff (by rw [hb, hw])
    refine ⟨fun s => ?_, ?_⟩
    · have h := hall ⟨s.1, by omega⟩
      simpa [w', s.2] using h
    · have h := hall ⟨t, Nat.lt_succ_self t⟩
      simpa [w'] using h
  · rintro ⟨hpref, hzero⟩
    have hsplit := binVal_split T (t + 1) (by omega) b
    have hsum1 :
        (∑ s : Fin (t + 1), bitNat (b ⟨s.1, by omega⟩) * 2 ^ (T - 1 - s.1)) = prefVal T t w := by
      rw [Fin.sum_univ_castSucc]
      have hlast : bitNat (b ⟨(Fin.last t).1, by omega⟩) * 2 ^ (T - 1 - (Fin.last t).1) = 0 := by
        have heq : (⟨(Fin.last t).1, by omega⟩ : Fin T) = ⟨t, ht⟩ := Fin.ext rfl
        rw [heq, hzero]; simp [bitNat]
      rw [hlast, add_zero]
      unfold prefVal
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fin.val_castSucc, hpref s]
    have htail := tail_sum_lt T (t + 1) (by omega) b
    have hpow_eq : T - (t + 1) = T - 1 - t := by omega
    rw [hpow_eq] at htail
    rw [hsplit, hsum1]
    omega

/-- Greedy disjoint interval partition of a subset `H ⊆ Fin n` with respect to `I`.
Each interval `(a, b)` has `a ≤ b` and `#({i ∈ H | a ≤ i ∧ i ≤ b} \ I) = k`. -/
private lemma exists_disjoint_intervals_in_fiber {n : ℕ} (H I : Finset (Fin n)) (k : ℕ) (hk : 0 < k) :
    ∃ (L : List (Fin n × Fin n)),
      L.length = #(H \ I) / k ∧
      (∀ ab ∈ L, ab.1 ≤ ab.2 ∧ #((H.filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2)) \ I) = k) ∧
      L.Pairwise (fun ab₁ ab₂ => ab₁.2 < ab₂.1) := by
  let S := (H \ I).sort (· ≤ ·)
  have hS_len : S.length = #(H \ I) := Finset.length_sort _
  have hS_sorted : S.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (H \ I) (· ≤ ·)
    have hnd := Finset.sort_nodup (H \ I) (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
      have h2 := List.pairwise_iff_getElem.mp hnd i j hi hj hij
      exact lt_of_le_of_ne h1 h2)
  have hS_mem : ∀ x, x ∈ S ↔ x ∈ H \ I := fun x => Finset.mem_sort _
  set m := #(H \ I) / k
  have hm_bound : m * k ≤ S.length := by rw [hS_len]; exact Nat.div_mul_le_self _ _
  have hidx_lt : ∀ j : ℕ, j < m → j * k + (k - 1) < S.length := by
    intro j hj
    have h1 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
    have h2 : j * k + k = (j + 1) * k := by ring
    omega
  let L' : List (Fin n × Fin n) := List.ofFn fun j : Fin m =>
    (S[j.1 * k]'(by have := hidx_lt j.1 j.2; omega),
     S[j.1 * k + (k - 1)]'(hidx_lt j.1 j.2))
  refine ⟨L', by simp [L'], ?_, ?_⟩
  · intro ab hab
    rw [List.mem_ofFn] at hab
    obtain ⟨j, rfl⟩ := hab
    have hj2 : j.1 * k + (k - 1) < S.length := hidx_lt j.1 j.2
    have hj1 : j.1 * k < S.length := by omega
    have hle : S[j.1 * k] ≤ S[j.1 * k + (k - 1)] := by
      by_cases hk1 : k = 1
      · simp [hk1]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hS_sorted _ _ hj1 hj2 (by omega))
    refine ⟨hle, ?_⟩
    have hcard_eq :
        #((H.filter (fun i => S[j.1 * k] ≤ i ∧ i ≤ S[j.1 * k + (k - 1)])) \ I) =
        #(Finset.Ico (j.1 * k) (j.1 * k + k)) := by
      symm
      refine Finset.card_bij (fun r hr => S[r]'(by
        rw [Finset.mem_Ico] at hr; omega)) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have hr_lt : r < S.length := by omega
        have hmem_HI : S[r] ∈ H \ I := (hS_mem _).mp (List.getElem_mem hr_lt)
        rw [Finset.mem_sdiff] at hmem_HI ⊢
        refine ⟨Finset.mem_filter.mpr ⟨hmem_HI.1, ?_, ?_⟩, hmem_HI.2⟩
        · by_cases heq : j.1 * k = r
          · simp [heq]
          · exact le_of_lt (List.pairwise_iff_getElem.mp hS_sorted _ _ hj1 hr_lt (by omega))
        · by_cases heq : r = j.1 * k + (k - 1)
          · simp [heq]
          · exact le_of_lt (List.pairwise_iff_getElem.mp hS_sorted _ _ hr_lt hj2 (by omega))
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_Ico] at hr₁ hr₂
        have hr₁_lt : r₁ < S.length := by omega
        have hr₂_lt : r₂ < S.length := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (List.pairwise_iff_getElem.mp hS_sorted _ _ hr₁_lt hr₂_lt hlt) heq
        · exact ne_of_gt (List.pairwise_iff_getElem.mp hS_sorted _ _ hr₂_lt hr₁_lt hgt) heq
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_filter] at hx
        have hxS : x ∈ S := (hS_mem x).mpr (Finset.mem_sdiff.mpr ⟨hx.1.1, hx.2⟩)
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hxS
        refine ⟨r, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt
          push Not at hlt
          have := List.pairwise_iff_getElem.mp hS_sorted _ _ hr_lt hj1 hlt
          exact not_le_of_gt this hx.1.2.1
        · by_contra hge
          push Not at hge
          have := List.pairwise_iff_getElem.mp hS_sorted _ _ hj2 hr_lt (by omega)
          exact not_le_of_gt this hx.1.2.2
    rw [hcard_eq, Nat.card_Ico]; omega
  · rw [List.pairwise_iff_getElem]
    intro i₁ i₂ hi₁ hi₂ hlt
    simp only [L', List.length_ofFn] at hi₁ hi₂
    simp only [L', List.getElem_ofFn]
    have h1 := hidx_lt i₁ hi₁
    have h2 := hidx_lt i₂ hi₂
    have h3 : (i₁ + 1) * k ≤ i₂ * k := Nat.mul_le_mul_right k hlt
    have h4 : i₁ * k + k = (i₁ + 1) * k := by ring
    exact List.pairwise_iff_getElem.mp hS_sorted _ _ h1 (by omega) (by omega)

/-- Exact product formula for avoiding a forbidden pattern on each of pairwise disjoint subsets. -/
private lemma card_avoid_disjoint_sets {α : Type*} [DecidableEq α]
    (U : Finset α) (𝒢 : Finset (Finset α))
    (hsub : ∀ G ∈ 𝒢, G ⊆ U)
    (hdisj : (𝒢 : Set (Finset α)).PairwiseDisjoint id)
    (f : Finset α → α → Bool) :
    #{c : {x // x ∈ U} → Bool | ∀ G ∈ 𝒢, ∃ x : {x // x ∈ U}, x.1 ∈ G ∧ c x ≠ f G x.1} *
      (∏ G ∈ 𝒢, 2 ^ #G) =
    2 ^ #U * (∏ G ∈ 𝒢, (2 ^ #G - 1)) := by
  induction 𝒢 using Finset.induction generalizing U with
  | empty =>
    simp
  | @insert G 𝒢' hG ih =>
    have hG_sub : G ⊆ U := hsub G (Finset.mem_insert_self G 𝒢')
    have h𝒢'_sub : ∀ G' ∈ 𝒢', G' ⊆ U \ G := by
      intro G' hG'
      rw [Finset.subset_sdiff]
      refine ⟨hsub G' (Finset.mem_insert_of_mem hG'), ?_⟩
      exact hdisj (Finset.mem_insert_of_mem hG') (Finset.mem_insert_self G 𝒢')
        (fun h => hG (h ▸ hG'))
    have h𝒢'_disj : (𝒢' : Set (Finset α)).PairwiseDisjoint id :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    let e : {x // x ∈ U} ≃ {x // x ∈ G} ⊕ {x // x ∈ U \ G} :=
      { toFun := fun x => if hx : x.1 ∈ G then Sum.inl ⟨x.1, hx⟩
          else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
        invFun := Sum.elim (fun x => ⟨x.1, hG_sub x.2⟩) (fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        left_inv := fun x => by
          by_cases hx : x.1 ∈ G <;> simp [hx]
        right_inv := fun s => by
          rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
          · simp [hx]
          · have hnot : x ∉ G := (Finset.mem_sdiff.mp hx).2
            simp [hnot] }
    let eFun : ({x // x ∈ U} → Bool) ≃ ({x // x ∈ G} → Bool) × ({x // x ∈ U \ G} → Bool) :=
      (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    let S₁ : Finset ({x // x ∈ G} → Bool) :=
      Finset.univ.filter (fun c₁ => ∃ x : {x // x ∈ G}, c₁ x ≠ f G x.1)
    let S₂ : Finset ({x // x ∈ U \ G} → Bool) :=
      Finset.univ.filter (fun c₂ => ∀ G' ∈ 𝒢', ∃ x : {x // x ∈ U \ G}, x.1 ∈ G' ∧ c₂ x ≠ f G' x.1)
    have hcard_eq :
        #{c : {x // x ∈ U} → Bool |
            ∀ G' ∈ insert G 𝒢', ∃ x : {x // x ∈ U}, x.1 ∈ G' ∧ c x ≠ f G' x.1} =
        #S₁ * #S₂ := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun c _ => eFun c) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · obtain ⟨x, hxG, hne⟩ := hc.2 G (Finset.mem_insert_self G 𝒢')
          refine ⟨⟨x.1, hxG⟩, ?_⟩
          simpa [eFun, e, hxG] using hne
        · intro G' hG'
          obtain ⟨x, hxG', hne⟩ := hc.2 G' (Finset.mem_insert_of_mem hG')
          have hxUG : x.1 ∈ U \ G := h𝒢'_sub G' hG' hxG'
          have hxnotG : x.1 ∉ G := (Finset.mem_sdiff.mp hxUG).2
          refine ⟨⟨x.1, hxUG⟩, hxG', ?_⟩
          simpa [eFun, e, hxnotG] using hne
      · intro c₁ _ c₂ _ h; exact eFun.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨eFun.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eFun.apply_symm_apply p⟩
        intro G' hG'
        rcases Finset.mem_insert.mp hG' with rfl | hG'
        · obtain ⟨x, hne⟩ := hp.1.2
          refine ⟨⟨x.1, hG_sub x.2⟩, x.2, ?_⟩
          simpa [eFun, e, x.2, Equiv.sumArrowEquivProdArrow] using hne
        · obtain ⟨x, hxG', hne⟩ := hp.2.2 G' hG'
          have hxnotG : x.1 ∉ G := (Finset.mem_sdiff.mp x.2).2
          refine ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, hxG', ?_⟩
          simpa [eFun, e, hxnotG, Equiv.sumArrowEquivProdArrow] using hne
    have hS₁_card : #S₁ = 2 ^ #G - 1 := by
      let bad : {x // x ∈ G} → Bool := fun x => f G x.1
      have hcomp : S₁ = Finset.univ.erase bad := by
        ext c
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨x, hx⟩ heq; exact hx (congrFun heq x)
        · intro hne
          by_contra hall
          push Not at hall
          exact hne (funext hall)
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hIH := ih (U \ G) h𝒢'_sub h𝒢'_disj
    have hcard_sdiff : #(U \ G) + #G = #U := by
      rw [Finset.card_sdiff_add_card_eq_card hG_sub]
    rw [hcard_eq, hS₁_card, Finset.prod_insert hG, Finset.prod_insert hG]
    calc
      (2 ^ #G - 1) * #S₂ * (2 ^ #G * ∏ G' ∈ 𝒢', 2 ^ #G')
        = (2 ^ #G - 1) * 2 ^ #G * (#S₂ * ∏ G' ∈ 𝒢', 2 ^ #G') := by ring
      _ = (2 ^ #G - 1) * 2 ^ #G * (2 ^ #(U \ G) * ∏ G' ∈ 𝒢', (2 ^ #G' - 1)) := by rw [hIH]
      _ = (2 ^ #(U \ G) * 2 ^ #G) * ((2 ^ #G - 1) * ∏ G' ∈ 𝒢', (2 ^ #G' - 1)) := by ring
      _ = 2 ^ #U * ((2 ^ #G - 1) * ∏ G' ∈ 𝒢', (2 ^ #G' - 1)) := by rw [← pow_add, hcard_sdiff]

/-- Bound version: if every `G ∈ 𝒢` has `#G ≤ B`, we replace `2^#G` by `2^B`. -/
private lemma card_avoid_disjoint_bound {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (B : ℕ)
    (hdisj : (𝒢 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hsize : ∀ G ∈ 𝒢, #G ≤ B)
    (f : Finset (Fin n) → Fin n → Bool) :
    #{c : Fin n → Bool | ∀ G ∈ 𝒢, ∃ i ∈ G, c i ≠ f G i} * (2 ^ B) ^ #𝒢 ≤
      2 ^ n * (2 ^ B - 1) ^ #𝒢 := by
  let e : (Fin n → Bool) ≃ ({x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (Equiv.refl Bool)
  have hcard_trans :
      #{c : Fin n → Bool | ∀ G ∈ 𝒢, ∃ i ∈ G, c i ≠ f G i} =
      #{c : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool |
          ∀ G ∈ 𝒢, ∃ x : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))},
            x.1 ∈ G ∧ c x ≠ f G x.1} := by
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, fun G hG => ?_⟩
      obtain ⟨i, hiG, hne⟩ := hc.2 G hG
      exact ⟨⟨i, Finset.mem_univ i⟩, hiG, hne⟩
    · intro c₁ _ c₂ _ h; exact e.injective h
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun G hG => ?_⟩, e.apply_symm_apply c⟩
      obtain ⟨x, hxG, hne⟩ := hc.2 G hG
      exact ⟨x.1, hxG, hne⟩
  have hexact := card_avoid_disjoint_sets (Finset.univ : Finset (Fin n)) 𝒢
    (fun G _ => Finset.subset_univ G) hdisj f
  simp only [Finset.card_univ, Fintype.card_fin] at hexact
  have hexact' :
      #{c : Fin n → Bool | ∀ G ∈ 𝒢, ∃ i ∈ G, c i ≠ f G i} * ∏ G ∈ 𝒢, 2 ^ #G =
      2 ^ n * ∏ G ∈ 𝒢, (2 ^ #G - 1) := by
    rw [hcard_trans]
    convert hexact
  have hprod_le :
      (∏ G ∈ 𝒢, (2 ^ #G - 1)) * (2 ^ B) ^ #𝒢 ≤ (∏ G ∈ 𝒢, 2 ^ #G) * (2 ^ B - 1) ^ #𝒢 := by
    rw [← Finset.prod_const (2 ^ B), ← Finset.prod_const (2 ^ B - 1),
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun G hG => ?_
    have hpow_le : 2 ^ #G ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (hsize G hG)
    have h1 : 1 ≤ 2 ^ #G := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
    zify [h1, h2]
    nlinarith
  have hpos : 0 < ∏ G ∈ 𝒢, 2 ^ #G :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun G _ => by positivity)
  set C := #{c : Fin n → Bool | ∀ G ∈ 𝒢, ∃ i ∈ G, c i ≠ f G i}
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    (∏ G ∈ 𝒢, 2 ^ #G) * (C * (2 ^ B) ^ #𝒢)
      = (C * ∏ G ∈ 𝒢, 2 ^ #G) * (2 ^ B) ^ #𝒢 := by ring
    _ = 2 ^ n * ((∏ G ∈ 𝒢, (2 ^ #G - 1)) * (2 ^ B) ^ #𝒢) := by
          rw [hexact']; ring
    _ ≤ 2 ^ n * ((∏ G ∈ 𝒢, 2 ^ #G) * (2 ^ B - 1) ^ #𝒢) := Nat.mul_le_mul_left _ hprod_le
    _ = (∏ G ∈ 𝒢, 2 ^ #G) * (2 ^ n * (2 ^ B - 1) ^ #𝒢) := by ring

/-- Stage-`t` failure predicate for subset `I ⊆ Fin n`. -/
private def FailsAt {n t : ℕ} (k : ℕ) (I : Finset (Fin n))
    (d₀ : Fin n → Fin t → Bool) (c : Fin n → Bool) : Prop :=
  ∃ (w : Fin t → Bool) (a b : Fin n),
    let S := Finset.univ.filter (fun i : Fin n => a ≤ i ∧ i ≤ b ∧ ∀ s : Fin t, d₀ i s = w s)
    k ≤ #(S \ I) ∧ ∀ i ∈ S, c i = (if i ∈ I then true else false)

/-- Recursive survival predicate through the first `t` stages. -/
private def Survives {n : ℕ} (k : ℕ) (I : Finset (Fin n)) :
    ∀ t : ℕ, (Fin n → Fin t → Bool) → Prop
  | 0, _ => True
  | t + 1, d =>
      Survives k I t (fun i s => d i s.castSucc) ∧
      ¬ FailsAt k I (fun i s => d i s.castSucc) (fun i => d i (Fin.last t))

/-- Single-stage survival bound: given `d₀ : Fin n → Fin t → Bool` with `2^t * 48 * k ≤ n`
and `#I ≤ n / 2`, at most a `((q-1)/q)^(n / (12*k))` fraction of next-bit vectors `c` survive. -/
private lemma single_stage_bound {n t k : ℕ} (hk : 0 < k)
    (I : Finset (Fin n)) (hI : #I ≤ n / 2)
    (ht_bound : 2 ^ t * (48 * k) ≤ n)
    (d₀ : Fin n → Fin t → Bool) :
    #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} * (2 ^ (4 * k)) ^ (n / (12 * k)) ≤
      2 ^ n * (2 ^ (4 * k) - 1) ^ (n / (12 * k)) := by
  let H : (Fin t → Bool) → Finset (Fin n) := fun w =>
    Finset.univ.filter (fun i : Fin n => ∀ s : Fin t, d₀ i s = w s)
  have hpart : ∀ w : Fin t → Bool, ∃ (L : List (Fin n × Fin n)),
      L.length = #(H w \ I) / k ∧
      (∀ ab ∈ L, ab.1 ≤ ab.2 ∧ #((H w |>.filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2)) \ I) = k) ∧
      L.Pairwise (fun ab₁ ab₂ => ab₁.2 < ab₂.1) :=
    fun w => exists_disjoint_intervals_in_fiber (H w) I k hk
  choose Lw hLw_len hLw_prop hLw_pw using hpart
  let allG : Finset (Finset (Fin n)) :=
    Finset.univ.biUnion fun w : Fin t → Bool =>
      ((Lw w).toFinset).image fun ab => (H w).filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2)
  have hne_empty : ∀ w ab, ab ∈ Lw w →
      ((H w).filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2)).Nonempty := by
    intro w ab hab
    have hcard := (hLw_prop w ab hab).2
    have hpos : 0 < #((H w).filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2) \ I) := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_sdiff.mp hi).1⟩
  have hLw_nodup : ∀ w, (Lw w).Nodup := by
    intro w
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hlt := List.pairwise_iff_getElem.mp (hLw_pw w) i j hi hj hij
    rw [heq] at hlt
    exact not_le_of_gt hlt (hLw_prop w _ (List.getElem_mem hj)).1
  have hG_disj : ∀ w₁ ab₁ w₂ ab₂, ab₁ ∈ Lw w₁ → ab₂ ∈ Lw w₂ →
      (w₁, ab₁) ≠ (w₂, ab₂) →
      Disjoint ((H w₁).filter (fun i => ab₁.1 ≤ i ∧ i ≤ ab₁.2))
               ((H w₂).filter (fun i => ab₂.1 ≤ i ∧ i ≤ ab₂.2)) := by
    intro w₁ ab₁ w₂ ab₂ h1 h2 hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    have hw : w₁ = w₂ := by
      have hH1 := (Finset.mem_filter.mp hi₁.1).2
      have hH2 := (Finset.mem_filter.mp hi₂.1).2
      funext s; rw [← hH1 s, hH2 s]
    subst hw
    have hab : ab₁ ≠ ab₂ := fun h => hne (by rw [h])
    obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem h2
    have hrne : r₁ ≠ r₂ := fun h => hab (by subst h; rfl)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · have hlt' := List.pairwise_iff_getElem.mp (hLw_pw w₁) r₁ r₂ hr₁ hr₂ hlt
      exact not_lt_of_ge (hi₂.2.1.trans hi₁.2.2) hlt'
    · have hlt' := List.pairwise_iff_getElem.mp (hLw_pw w₁) r₂ r₁ hr₂ hr₁ hgt
      exact not_lt_of_ge (hi₁.2.1.trans hi₂.2.2) hlt'
  have hallG_card : #allG = ∑ w : Fin t → Bool, #(H w \ I) / k := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_image_of_injOn]
      · rw [List.toFinset_card_of_nodup (hLw_nodup w), hLw_len w]
      · intro ab₁ h1 ab₂ h2 heq
        dsimp only at heq
        rw [Finset.mem_coe, List.mem_toFinset] at h1 h2
        by_contra hne
        have hd := hG_disj w ab₁ w ab₂ h1 h2 (fun h => hne (Prod.mk.inj h).2)
        rw [heq, disjoint_self] at hd
        exact (hne_empty w ab₂ h2).ne_empty hd
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro G hG1 hG2
      rw [Finset.mem_image] at hG1 hG2
      obtain ⟨ab₁, hab₁, rfl⟩ := hG1
      obtain ⟨ab₂, hab₂, heq⟩ := hG2
      rw [List.mem_toFinset] at hab₁ hab₂
      have hd := hG_disj w₁ ab₁ w₂ ab₂ hab₁ hab₂ (fun h => hne (Prod.mk.inj h).1)
      rw [heq, disjoint_self] at hd
      exact (hne_empty w₁ ab₁ hab₁).ne_empty hd
  have hsum_fibers : ∑ w : Fin t → Bool, #(H w \ I) = n - #I := by
    have hdisj_H : ∀ w₁ w₂ : Fin t → Bool, w₁ ≠ w₂ → Disjoint (H w₁ \ I) (H w₂ \ I) := by
      intro w₁ w₂ hne
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi2).1).2
      exact hne (funext fun s => (h1 s).symm.trans (h2 s))
    have hunion : (Finset.univ.biUnion fun w : Fin t → Bool => H w \ I) = Finset.univ \ I := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, H,
        Finset.mem_filter]
      exact ⟨fun ⟨_, _, hi⟩ => hi, fun hi => ⟨fun s => d₀ i s, fun _ => rfl, hi⟩⟩
    rw [← Finset.card_biUnion (fun w₁ _ w₂ _ h => hdisj_H w₁ w₂ h), hunion,
        Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hall_4k : n ≤ 4 * k * #allG := by
    have hstep : ∀ w : Fin t → Bool, #(H w \ I) ≤ k * (#(H w \ I) / k) + k := fun w => by
      have := Nat.div_add_mod (#(H w \ I)) k
      have := Nat.mod_lt (#(H w \ I)) hk
      omega
    have hsum_le : ∑ w : Fin t → Bool, #(H w \ I) ≤
        ∑ w : Fin t → Bool, (k * (#(H w \ I) / k) + k) :=
      Finset.sum_le_sum fun w _ => hstep w
    rw [hsum_fibers, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        smul_eq_mul, ← hallG_card] at hsum_le
    have h2t : 2 ^ t * k * 48 ≤ n := by linarith
    have hI2 : 2 * #I ≤ n := by omega
    have h1 : n ≤ 2 * (k * #allG + 2 ^ t * k) := by omega
    linarith
  have hallG_disj : (allG : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro G₁ hG₁ G₂ hG₂ hne
    simp only [allG, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, List.mem_toFinset] at hG₁ hG₂
    obtain ⟨w₁, ab₁, hab₁, rfl⟩ := hG₁
    obtain ⟨w₂, ab₂, hab₂, rfl⟩ := hG₂
    exact hG_disj w₁ ab₁ w₂ ab₂ hab₁ hab₂ (fun h => hne (by cases h; rfl))
  let goodG := allG.filter (fun G => #G < 4 * k)
  let badG := allG.filter (fun G => 4 * k ≤ #G)
  have hgood_add_bad : #goodG + #badG = #allG := by
    have := Finset.card_filter_add_card_filter_not (s := allG) (p := fun G => #G < 4 * k)
    simpa [goodG, badG, not_lt] using this
  have hG_sdiff : ∀ G ∈ allG, #(G \ I) = k := by
    intro G hG
    simp only [allG, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      List.mem_toFinset] at hG
    obtain ⟨w, ab, hab, rfl⟩ := hG
    exact (hLw_prop w ab hab).2
  have hbad_le : 3 * k * #badG ≤ #I := by
    calc
      3 * k * #badG = ∑ _G ∈ badG, (3 * k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ badG, #(G ∩ I) := by
          refine Finset.sum_le_sum fun G hG => ?_
          rw [Finset.mem_filter] at hG
          have hsdiff := hG_sdiff G hG.1
          have hadd := Finset.card_sdiff_add_card_inter G I
          omega
      _ = #(badG.biUnion fun G => G ∩ I) := by
          rw [Finset.card_biUnion]
          intro G₁ h1 G₂ h2 hne
          have hd := hallG_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
          exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
      _ ≤ #I := Finset.card_le_card (by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨_, _, hxI⟩ := hx
          exact (Finset.mem_inter.mp hxI).2)
  have hgood_ge : n / (12 * k) ≤ #goodG := by
    have hmul12 : 12 * k * (n / (12 * k)) ≤ n := Nat.mul_div_le n (12 * k)
    have h6 : 6 * k * #badG ≤ n := by
      have : 2 * #I ≤ n := by omega
      linarith
    have h12 : 12 * k * (n / (12 * k)) ≤ 12 * k * #goodG := by
      have hsum : 12 * k * #goodG + 12 * k * #badG = 12 * k * #allG := by
        rw [← mul_add, hgood_add_bad]
      linarith
    exact Nat.le_of_mul_le_mul_left h12 (by omega)
  obtain ⟨𝒢, h𝒢_sub, h𝒢_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let f : Finset (Fin n) → Fin n → Bool := fun _ i => if i ∈ I then true else false
  have hsurv_sub :
      Finset.univ.filter (fun c : Fin n → Bool => ¬ FailsAt k I d₀ c) ⊆
      Finset.univ.filter (fun c : Fin n → Bool => ∀ G ∈ 𝒢, ∃ i ∈ G, c i ≠ f G i) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, fun G hG => ?_⟩
    have hG_all : G ∈ allG := (Finset.mem_filter.mp (h𝒢_sub hG)).1
    simp only [allG, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      List.mem_toFinset] at hG_all
    obtain ⟨w, ab, hab, rfl⟩ := hG_all
    by_contra hall
    push Not at hall
    apply hc.2
    have hS_eq :
        Finset.univ.filter (fun i : Fin n => ab.1 ≤ i ∧ i ≤ ab.2 ∧ ∀ s : Fin t, d₀ i s = w s) =
        (H w).filter (fun i => ab.1 ≤ i ∧ i ≤ ab.2) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
      tauto
    refine ⟨w, ab.1, ab.2, ?_, ?_⟩
    · rw [hS_eq, (hLw_prop w ab hab).2]
    · intro i hi
      rw [hS_eq] at hi
      exact hall i hi
  have h𝒢_disj : (𝒢 : Set (Finset (Fin n))).PairwiseDisjoint id :=
    hallG_disj.subset (by intro G hG; exact (Finset.mem_filter.mp (h𝒢_sub hG)).1)
  have h𝒢_size : ∀ G ∈ 𝒢, #G ≤ 4 * k := fun G hG =>
    le_of_lt (Finset.mem_filter.mp (h𝒢_sub hG)).2
  have hbound := card_avoid_disjoint_bound 𝒢 (4 * k) h𝒢_disj h𝒢_size f
  rw [h𝒢_card] at hbound
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsurv_sub)).trans hbound

/-- Multi-stage survival bound by induction on `t`. -/
private lemma multi_stage_bound {n k T : ℕ} (hk : 0 < k)
    (I : Finset (Fin n)) (hI : #I ≤ n / 2)
    (hT_bound : ∀ t < T, 2 ^ t * (48 * k) ≤ n) :
    ∀ t ≤ T,
      #{d : Fin n → Fin t → Bool | Survives k I t d} *
        (2 ^ (4 * k)) ^ (t * (n / (12 * k))) ≤
      2 ^ (t * n) * (2 ^ (4 * k) - 1) ^ (t * (n / (12 * k))) := by
  intro t ht
  induction t with
  | zero =>
    simp [Survives]
  | succ t ih =>
    have hIH := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < T := ht
    let e : (Fin n → Fin (t + 1) → Bool) ≃ (Fin n → Fin t → Bool) × (Fin n → Bool) :=
      { toFun := fun d => (fun i s => d i s.castSucc, fun i => d i (Fin.last t))
        invFun := fun p i => Fin.snoc (p.1 i) (p.2 i)
        left_inv := fun d => by
          funext i s
          refine Fin.lastCases ?_ ?_ s
          · simp [Fin.snoc]
          · intro s'; simp [Fin.snoc]
        right_inv := fun ⟨d₀, c⟩ => by
          ext i s
          · simp [Fin.snoc]
          · simp [Fin.snoc] }
    let S_prev := Finset.univ.filter (fun d₀ : Fin n → Fin t → Bool => Survives k I t d₀)
    have hcard_sum :
        #{d : Fin n → Fin (t + 1) → Bool | Survives k I (t + 1) d} =
        ∑ d₀ ∈ S_prev, #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun d _ => ⟨(e d).1, (e d).2⟩) ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter] at hd
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hd.2.1⟩, ⟨Finset.mem_univ _, hd.2.2⟩⟩
      · intro d₁ _ d₂ _ h
        apply e.injective
        exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      · intro ⟨d₀, c⟩ hp
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨e.symm (d₀, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have h1 : (fun i s => e.symm (d₀, c) i s.castSucc) = d₀ :=
            congrArg Prod.fst (e.apply_symm_apply (d₀, c))
          have h2 : (fun i => e.symm (d₀, c) i (Fin.last t)) = c :=
            congrArg Prod.snd (e.apply_symm_apply (d₀, c))
          exact ⟨h1.symm ▸ hp.1.2, h1.symm ▸ h2.symm ▸ hp.2.2⟩
        · simp [e.apply_symm_apply]
    set q := 2 ^ (4 * k)
    set M := n / (12 * k)
    rw [hcard_sum, Finset.sum_mul]
    have hstep_sum :
        (∑ d₀ ∈ S_prev, #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} * q ^ M) ≤
        #S_prev * (2 ^ n * (q - 1) ^ M) := by
      calc
        ∑ d₀ ∈ S_prev, #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} * q ^ M
          ≤ ∑ _d₀ ∈ S_prev, (2 ^ n * (q - 1) ^ M) :=
              Finset.sum_le_sum fun d₀ _ => single_stage_bound hk I hI (hT_bound t ht_lt) d₀
        _ = #S_prev * (2 ^ n * (q - 1) ^ M) := by rw [Finset.sum_const, smul_eq_mul]
    have hpow_M : (t + 1) * M = t * M + M := by ring
    have hpow_n : (t + 1) * n = t * n + n := by ring
    rw [hpow_M, hpow_n, pow_add, pow_add, pow_add]
    calc
      ∑ d₀ ∈ S_prev, #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} * (q ^ (t * M) * q ^ M)
        = (∑ d₀ ∈ S_prev, #{c : Fin n → Bool | ¬ FailsAt k I d₀ c} * q ^ M) * q ^ (t * M) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (#S_prev * (2 ^ n * (q - 1) ^ M)) * q ^ (t * M) :=
            Nat.mul_le_mul_right _ hstep_sum
      _ = (#S_prev * q ^ (t * M)) * (2 ^ n * (q - 1) ^ M) := by ring
      _ ≤ (2 ^ (t * n) * (q - 1) ^ (t * M)) * (2 ^ n * (q - 1) ^ M) :=
            Nat.mul_le_mul_right _ hIH
      _ = 2 ^ (t * n) * 2 ^ n * ((q - 1) ^ (t * M) * (q - 1) ^ M) := by ring

/-- Elementary Bernoulli inequality in `ℕ`: `2 * (q - 1)^q < q^q` for every `q ≥ 2`. -/
private lemma bernoulli_strict (q : ℕ) (hq : 2 ≤ q) : 2 * (q - 1) ^ q < q ^ q := by
  have hstep : ∀ m : ℕ, (q - 1) ^ m + m * (q - 1) ^ (m - 1) ≤ q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp; omega
      | succ m =>
        calc
          (q - 1) ^ (m + 2) + (m + 2) * (q - 1) ^ (m + 1)
            = ((q - 1) ^ (m + 1) + (m + 1) * (q - 1) ^ m) * (q - 1) + (q - 1) ^ (m + 1) := by
                ring
          _ ≤ ((q - 1) ^ (m + 1) + (m + 1) * (q - 1) ^ m) * (q - 1) +
              ((q - 1) ^ (m + 1) + (m + 1) * (q - 1) ^ m) := by omega
          _ = ((q - 1) ^ (m + 1) + (m + 1) * (q - 1) ^ m) * ((q - 1) + 1) := by ring
          _ = ((q - 1) ^ (m + 1) + (m + 1) * (q - 1) ^ m) * q := by
                rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
          _ ≤ q ^ (m + 1) * q := Nat.mul_le_mul_right q ih
          _ = q ^ (m + 2) := by ring
  have h := hstep q
  have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega : 1 ≤ q)
  have hpos : 0 < (q - 1) ^ (q - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hpow : (q - 1) ^ q = (q - 1) ^ (q - 1) * (q - 1) := by
    calc
      (q - 1) ^ q = (q - 1) ^ ((q - 1) + 1) := by rw [hq1]
      _ = (q - 1) ^ (q - 1) * (q - 1) := pow_succ _ _
  nlinarith

/-- If `¬ Survives k I T d`, then `I` fails at some stage `t < T`. -/
private lemma exists_failsAt_of_not_survives {n k : ℕ} (I : Finset (Fin n)) :
    ∀ (t : ℕ) (d : Fin n → Fin t → Bool), ¬ Survives k I t d →
      ∃ (s : ℕ) (hs : s < t),
        FailsAt k I (fun i (r : Fin s) => d i ⟨r.1, by omega⟩) (fun i => d i ⟨s, hs⟩) := by
  intro t
  induction t with
  | zero => intro d h; exact absurd trivial h
  | succ t ih =>
    intro d h
    simp only [Survives, not_and_or, not_not] at h
    rcases h with hprev | hnow
    · obtain ⟨s, hs, hfail⟩ := ih (fun i r => d i r.castSucc) hprev
      exact ⟨s, by omega, hfail⟩
    · exact ⟨t, Nat.lt_succ_self t, hnow⟩

end Proof

/--
If $A'$ is required to be a subset of $A$, then the answer to `green_76` is no, even with $1000$
replaced by any constant. [Gr24] attributes this remark to Alon. It follows from
[PT13, Lemma 4.1], which [Gr24] cites as Lemma 3.1, its number in the arXiv version.
-/
theorem green_76.variants.subset :
    ¬ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' ⊆ A, #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  classical
  rintro ⟨k, hk_all⟩
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨A', -, -, hhit⟩ := hk_all ∅
    obtain ⟨p, -, hp⟩ := hhit (1, 1) (0, 0) (Nat.zero_le _)
    have := hp.1.trans hp.2
    have h10 : (1 : ℝ) ≤ 0 := this.1
    linarith
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  set q := 2 ^ (4 * k)
  have hq : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  set T := 12 * k * q
  have hT_pos : 0 < T := by positivity
  set n := 48 * k * 2 ^ T
  have hn_pos : 0 < n := by positivity
  have hT_bound : ∀ t < T, 2 ^ t * (48 * k) ≤ n := by
    intro t ht
    have hpow : 2 ^ t ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (le_of_lt ht)
    have : 2 ^ t * (48 * k) ≤ 2 ^ T * (48 * k) := Nat.mul_le_mul_right _ hpow
    show 2 ^ t * (48 * k) ≤ 48 * k * 2 ^ T
    linarith
  have hM_eq : n / (12 * k) = 4 * 2 ^ T := by
    have : n = 12 * k * (4 * 2 ^ T) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  have hTM_eq : T * (n / (12 * k)) = n * q := by
    rw [hM_eq]; ring
  let badD := Finset.univ.filter fun d : Fin n → Fin T → Bool =>
    ∃ I : Finset (Fin n), #I ≤ n / 2 ∧ Survives k I T d
  let smallI := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => #I ≤ n / 2)
  have hbadD_sub : badD ⊆ smallI.biUnion fun I =>
      Finset.univ.filter (fun d : Fin n → Fin T → Bool => Survives k I T d) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨I, hI, hS⟩ := hd.2
    rw [Finset.mem_biUnion]
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  have hbadD_bound : #badD * q ^ (n * q) ≤ 2 ^ n * (2 ^ (T * n) * (q - 1) ^ (n * q)) := by
    calc
      #badD * q ^ (n * q)
        ≤ #(smallI.biUnion fun I =>
              Finset.univ.filter (fun d : Fin n → Fin T → Bool => Survives k I T d)) *
            q ^ (n * q) := Nat.mul_le_mul_right _ (Finset.card_le_card hbadD_sub)
      _ ≤ (∑ I ∈ smallI, #{d : Fin n → Fin T → Bool | Survives k I T d}) * q ^ (n * q) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ I ∈ smallI, #{d : Fin n → Fin T → Bool | Survives k I T d} * q ^ (n * q) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _I ∈ smallI, (2 ^ (T * n) * (q - 1) ^ (n * q)) := by
            refine Finset.sum_le_sum fun I hI => ?_
            have h := multi_stage_bound hk I (Finset.mem_filter.mp hI).2 hT_bound T (le_refl T)
            rwa [hTM_eq] at h
      _ = #smallI * (2 ^ (T * n) * (q - 1) ^ (n * q)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ n * (2 ^ (T * n) * (q - 1) ^ (n * q)) := by
            refine Nat.mul_le_mul_right _ ?_
            calc
              #smallI ≤ #(Finset.univ : Finset (Finset (Fin n))) :=
                Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hstrict : 2 ^ n * (q - 1) ^ (n * q) < q ^ (n * q) := by
    have hb := bernoulli_strict q hq
    have hpow := Nat.pow_lt_pow_left hb (Nat.ne_of_gt hn_pos)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q n] at hpow
    exact hpow
  have hcard_lt : #badD < Fintype.card (Fin n → Fin T → Bool) := by
    have htot : Fintype.card (Fin n → Fin T → Bool) = 2 ^ (T * n) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul]
    rw [htot]
    refine Nat.lt_of_mul_lt_mul_right (a := q ^ (n * q)) ?_
    calc
      #badD * q ^ (n * q)
        ≤ 2 ^ n * (2 ^ (T * n) * (q - 1) ^ (n * q)) := hbadD_bound
      _ = 2 ^ (T * n) * (2 ^ n * (q - 1) ^ (n * q)) := by ring
      _ < 2 ^ (T * n) * q ^ (n * q) :=
            Nat.mul_lt_mul_of_pos_left hstrict (Nat.pos_of_ne_zero (by positivity))
  have hne_univ : badD ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hcard_lt; exact lt_irrefl _ hcard_lt
  obtain ⟨d, hd_not⟩ : ∃ d : Fin n → Fin T → Bool, d ∉ badD := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_of_forall hall)
  have hd_good : ∀ I : Finset (Fin n), #I ≤ n / 2 → ¬ Survives k I T d := by
    intro I hI hS
    exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, hS⟩)
  let pt : Fin n → ℝ × ℝ := fun i => ((binVal T (d i) : ℝ), (i.1 : ℝ))
  have hpt_inj : Function.Injective pt := by
    intro i₁ i₂ h
    have h2 : (i₁.1 : ℝ) = (i₂.1 : ℝ) := congrArg Prod.snd h
    exact Fin.ext (Nat.cast_injective h2)
  let A : Finset (ℝ × ℝ) := Finset.univ.image pt
  have hA_card : #A = n := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A', hA'_sub, hA'_card, hA'_hit⟩ := hk_all A
  rw [hA_card] at hA'_card
  let I : Finset (Fin n) := Finset.univ.filter (fun i => pt i ∈ A')
  have hI_card : #I = #A' := by
    symm
    refine Finset.card_bij (fun p hp => (Finset.mem_image.mp (hA'_sub hp)).choose) ?_ ?_ ?_
    · intro p hp
      have hspec := (Finset.mem_image.mp (hA'_sub hp)).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hp⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_image.mp (hA'_sub hp₁)).choose_spec.2
      have h2 := (Finset.mem_image.mp (hA'_sub hp₂)).choose_spec.2
      rw [← h1, ← h2, heq]
    · intro i hi
      have hmem : pt i ∈ A' := (Finset.mem_filter.mp hi).2
      refine ⟨pt i, hmem, ?_⟩
      exact hpt_inj (Finset.mem_image.mp (hA'_sub hmem)).choose_spec.2
  have hI_le : #I ≤ n / 2 := hI_card ▸ hA'_card
  have hnotS := hd_good I hI_le
  obtain ⟨t, ht, w, a, b, hcard_S, hpat⟩ := exists_failsAt_of_not_survives I T d hnotS
  let S := Finset.univ.filter
    (fun i : Fin n => a ≤ i ∧ i ≤ b ∧ ∀ s : Fin t, d i ⟨s.1, by omega⟩ = w s)
  let lo : ℝ × ℝ := ((prefVal T t w : ℝ), (a.1 : ℝ))
  let hi : ℝ × ℝ := (((prefVal T t w + 2 ^ (T - 1 - t) - 1 : ℕ) : ℝ), (b.1 : ℝ))
  have hmem_R : ∀ i : Fin n,
      pt i ∈ Set.Icc lo hi ↔
        (a ≤ i ∧ i ≤ b ∧ (∀ s : Fin t, d i ⟨s.1, by omega⟩ = w s) ∧ d i ⟨t, ht⟩ = false) := by
    intro i
    simp only [Set.mem_Icc, Prod.le_def, pt, lo, hi, Nat.cast_le]
    have hb := binVal_mem_Icc_iff T t ht w (d i)
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      obtain ⟨hw, hf⟩ := hb.mp ⟨h1, h3⟩
      exact ⟨Fin.le_def.mpr h2, Fin.le_def.mpr h4, hw, hf⟩
    · rintro ⟨h1, h2, hw, hf⟩
      obtain ⟨hlo, hhi⟩ := hb.mpr ⟨hw, hf⟩
      exact ⟨⟨hlo, Fin.le_def.mp h1⟩, ⟨hhi, Fin.le_def.mp h2⟩⟩
  have hrich : k ≤ #{p ∈ A | p ∈ Set.Icc lo hi} := by
    calc
      k ≤ #(S \ I) := hcard_S
      _ = #((S \ I).image pt) := (Finset.card_image_of_injective _ hpt_inj).symm
      _ ≤ #{p ∈ A | p ∈ Set.Icc lo hi} := by
          refine Finset.card_le_card ?_
          intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨i, hi, rfl⟩ := hp
          rw [Finset.mem_sdiff] at hi
          have hiS := Finset.mem_filter.mp hi.1
          have hdi : d i ⟨t, ht⟩ = false := by
            have h := hpat i hi.1
            simpa [hi.2] using h
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pt (Finset.mem_univ i), ?_⟩
          exact (hmem_R i).mpr ⟨hiS.2.1, hiS.2.2.1, hiS.2.2.2, hdi⟩
  obtain ⟨p, hpA', hpR⟩ := hA'_hit lo hi hrich
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hA'_sub hpA')
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpA'⟩
  obtain ⟨ha, hb, hw, hfalse⟩ := (hmem_R i).mp hpR
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, hb, hw⟩
  have htrue : d i ⟨t, ht⟩ = true := by
    have h := hpat i hiS
    simpa [hiI] using h
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end Green76
