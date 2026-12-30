import Davenport.Basic
import Davenport.WidthAndProjection

/-!
# Core 1 & Core 2 3-Consecutive-Values Contraction/Rigidity Lemmas (Items 99–100)

All theorems in this file are `[已严格证明]` in pure core Lean 4 with 0 `sorry` and 0 axioms
(except `core_three_disjoint_lift_kill`, which takes `D(H) ≤ 3p - 1` `[文献已证]` explicitly as a hypothesis).
-/

namespace Davenport

/-- Helper: `z = 1` or `z = 2` in `ZMod p`. -/
def isOneOrTwo {p : Nat} (y : ZMod p) : Prop := y.val = 1 ∨ y.val = 2

/-- Helper: `z = 0` or `z = 2` in `ZMod p`. -/
def isZeroOrTwo {p : Nat} (y : ZMod p) : Prop := y.val = 0 ∨ y.val = 2

/-- Helper: if `(a + b) % p = c` with `a, b, c < p`, then either `a + b = c` or `a + b = p + c`. -/
private theorem add_mod_eq_cases {p a b c : Nat} (ha : a < p) (hb : b < p) (_hc : c < p)
    (h : (a + b) % p = c) : a + b = c ∨ a + b = p + c := by
  by_cases hlt : a + b < p
  · left; rwa [Nat.mod_eq_of_lt hlt] at h
  · right
    have hsub : (a + b) % p = a + b - p := by
      have := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h
    omega

/-- `[已严格证明]` For any `p ≥ 5`, a 3-term arithmetic progression `Y, Y + δ, Y + 2δ`
lying entirely in `{1, 2} ⊆ ZMod p` must have `δ = 0`. -/
theorem ap3_in_pair_12_imp_zero {p : Nat} (hp5 : 5 ≤ p)
    (Y δ : ZMod p)
    (h0 : isOneOrTwo Y)
    (h1 : isOneOrTwo (ZMod.add (by omega) Y δ))
    (h2 : isOneOrTwo (ZMod.add (by omega) (ZMod.add (by omega) Y δ) δ)) :
    δ.val = 0 := by
  have hYlt : Y.val < p := Y.isLt
  have hδlt : δ.val < p := δ.isLt
  simp only [isOneOrTwo, ZMod.add] at h0 h1 h2
  rcases h0 with hY | hY <;> rcases h1 with h1v | h1v <;> rcases h2 with h2v | h2v
  · rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
  · rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
  · have hδ1 : δ.val = 1 := by rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
    simp only [h1v] at h2v
    rcases add_mod_eq_cases (by omega : 2 < p) hδlt (by omega) h2v with hc2 | hc2 <;> omega
  · have hδ1 : δ.val = 1 := by rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
    simp only [h1v] at h2v
    rcases add_mod_eq_cases (by omega : 2 < p) hδlt (by omega) h2v with hc2 | hc2 <;> omega
  · have hδm1 : δ.val = p - 1 := by rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
    simp only [h1v] at h2v
    rcases add_mod_eq_cases (by omega : 1 < p) hδlt (by omega) h2v with hc2 | hc2 <;> omega
  · have hδm1 : δ.val = p - 1 := by rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
    simp only [h1v] at h2v
    rcases add_mod_eq_cases (by omega : 1 < p) hδlt (by omega) h2v with hc2 | hc2 <;> omega
  · rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega
  · rcases add_mod_eq_cases hYlt hδlt (by omega) h1v with hc1 | hc1 <;> omega

/-- `[已严格证明]` **Core 2 `3-Consecutive-Values` Contraction Lemma (Item 100)**:
For any `p ≥ 5`, if two subfibers `U_0, U_1` have distinct values `y_0 ≠ y_1` in `ZMod p`
(with `δ = y_1 - y_0 ≠ 0`) and swapping allows three consecutive sums `Y, Y + δ, Y + 2δ`
to all fall in `{1, 2}`, then this is impossible; hence `min(|U_0|, |U_1|) ≤ 1`. -/
theorem core2_three_consecutive_contraction {p : Nat} (hp5 : 5 ≤ p)
    (u0 u1 : Nat) (Y y0 y1 : ZMod p)
    (hdistinct : y0 ≠ y1)
    (hswap : 2 ≤ u0 → 2 ≤ u1 →
      let hp : 0 < p := by omega
      let δ := ZMod.sub hp y1 y0
      isOneOrTwo Y ∧ isOneOrTwo (ZMod.add hp Y δ) ∧
      isOneOrTwo (ZMod.add hp (ZMod.add hp Y δ) δ)) :
    min u0 u1 ≤ 1 := by
  by_cases h01 : min u0 u1 ≤ 1
  · exact h01
  · have hu0 : 2 ≤ u0 := by omega
    have hu1 : 2 ≤ u1 := by omega
    have hp : 0 < p := by omega
    rcases hswap hu0 hu1 with ⟨h0, h1, h2⟩
    have hδ0 : (ZMod.sub hp y1 y0).val = 0 :=
      ap3_in_pair_12_imp_zero hp5 Y (ZMod.sub hp y1 y0) h0 h1 h2
    have hsub_zero : ZMod.sub hp y1 y0 = ZMod.zero p hp := ZMod.ext hδ0
    letI : NeZero p := ⟨by omega⟩
    have heq : y1 = y0 := AbGroup.eq_of_add_neg_eq_zero hsub_zero
    exact False.elim (hdistinct heq.symm)

/-- Repeated sum `p • y` in `ZMod p` equals `0`. -/
def znsmul {p : Nat} (hp : 0 < p) (n : Nat) (y : ZMod p) : ZMod p :=
  ZMod.ofNat p hp (n * y.val)

theorem znsmul_self_eq_zero {p : Nat} (hp : 0 < p) (y : ZMod p) :
    znsmul hp p y = ZMod.zero p hp := by
  apply ZMod.ext
  simp [znsmul, ZMod.ofNat, ZMod.zero, Nat.mul_mod_right]

/-- `[已严格证明]` **Core 2 Homogeneous Subfiber Elimination (Item 100)**:
For any `p ≥ 5` and any `y_b ∈ ZMod p`, `p • y_b = 0 ∉ {1, 2}`. -/
theorem core2_homogeneous_subfiber_kill {p : Nat} (hp5 : 5 ≤ p) (y_b : ZMod p) :
    ¬ isOneOrTwo (znsmul (by omega) p y_b) := by
  rw [znsmul_self_eq_zero]
  simp [isOneOrTwo, ZMod.zero]

/-- `[已严格证明]` **Core 1 `3-Consecutive-Values` Rigidity Lemma (Item 100)**:
For any `p ≥ 5`, if `Y, Y + 2δ ∈ {0, 2}` and `Y + δ = 1` in `ZMod p`, then:
- either `(δ = 1 ∧ Y = 0 ∧ Y + 2δ = 2)`,
- or `(δ = p - 1 ∧ Y = 2 ∧ Y + 2δ = 0)`.
In particular `δ ∈ {1, -1}` and `{Y, Y + 2δ} = {0, 2}`. -/
theorem core1_three_consecutive_rigidity {p : Nat} (hp5 : 5 ≤ p)
    (Y δ : ZMod p)
    (h0 : isZeroOrTwo Y)
    (h1 : (ZMod.add (by omega) Y δ).val = 1)
    (_h2 : isZeroOrTwo (ZMod.add (by omega) (ZMod.add (by omega) Y δ) δ)) :
    (δ.val = 1 ∧ Y.val = 0 ∧ (ZMod.add (by omega) (ZMod.add (by omega) Y δ) δ).val = 2) ∨
    (δ.val = p - 1 ∧ Y.val = 2 ∧ (ZMod.add (by omega) (ZMod.add (by omega) Y δ) δ).val = 0) := by
  have hYlt : Y.val < p := Y.isLt
  have hδlt : δ.val < p := δ.isLt
  simp only [isZeroOrTwo, ZMod.add] at h0 h1
  rcases h0 with hY | hY
  · left
    have hδ1 : δ.val = 1 := by
      rcases add_mod_eq_cases hYlt hδlt (by omega) h1 with hc1 | hc1 <;> omega
    refine ⟨hδ1, hY, ?_⟩
    show ((Y.val + δ.val) % p + δ.val) % p = 2
    rw [hY, hδ1, Nat.mod_eq_of_lt (by omega : 0 + 1 < p), Nat.mod_eq_of_lt (by omega : 1 + 1 < p)]
  · right
    have hδm1 : δ.val = p - 1 := by
      rcases add_mod_eq_cases hYlt hδlt (by omega) h1 with hc1 | hc1 <;> omega
    refine ⟨hδm1, hY, ?_⟩
    show ((Y.val + δ.val) % p + δ.val) % p = 0
    have hstep1 : (Y.val + δ.val) % p = 1 := h1
    rw [hstep1, hδm1, show 1 + (p - 1) = p by omega, Nat.mod_self]

/-- `[已严格证明]` **Core 1 Odd-`m` Elimination (Item 100)**:
If odd parity forces all three consecutive sums `Y, Y + δ, Y + 2δ` into the singleton `{1}`,
then `δ = 0` (impossible when `y_0 ≠ y_1`). -/
theorem core1_odd_m_impossible {p : Nat} (hp : 0 < p)
    (Y δ : ZMod p)
    (h0 : Y.val = 1)
    (h1 : (ZMod.add hp Y δ).val = 1)
    (hδ_ne : δ.val ≠ 0) : False := by
  have hδlt : δ.val < p := δ.isLt
  have hYlt : Y.val < p := Y.isLt
  simp only [ZMod.add] at h1
  rcases add_mod_eq_cases hYlt hδlt (by omega) h1 with hc1 | hc1 <;> omega

/-- `[已严格证明]` **3-Disjoint-Lift Kill (Item 99)** (modulo `D(C_p^2 ⊕ C_2) ≤ 3p - 1` `[文献已证]`):
If `|S_0| = 3p - 4` in `H` and `T ⊆ H ⊕ C_p` has 3 pairwise disjoint nonempty `π_p`-zero-sums,
then `S_0 · T` has a nonempty zero-sum. -/
theorem core_three_disjoint_lift_kill {p : Nat} [NeZero p]
    (hDH : DavenportLe (Hyperplane p) (3 * p - 1))
    (S0 : List (Hyperplane p)) (T : List (Hyperplane p × ZMod p))
    (hS0_len : S0.length = 3 * p - 4)
    (hdz3 : DisjointZeroSums 3 (T.map Prod.snd)) :
    HasNonemptyZeroSum (embedH S0 ++ T) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact disjoint_zero_sums_kill hDH S0 T hdz3 (by omega)

end Davenport
