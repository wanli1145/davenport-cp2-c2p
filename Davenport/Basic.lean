/-!
# Davenport Constant Research: Basic Definitions & Pigeonhole Lemma

Self-contained core Lean 4 formalization of the foundational definitions for
`D(C_p^2 ⊕ C_{2p}) = 4p - 2` (synced with `RESEARCH_STATE.md` through Item 102).

Evidence tier labels used throughout comments:
- `[已严格证明]` : proved completely in Lean with 0 `sorry` and 0 non-standard axioms
- `[精确计算已验证]` : exact finite computation recorded in `RESEARCH_STATE.md`
- `[独立复核已验证]` : independently audited computation
- `[文献已证]` : classical published theorem (explicitly marked `axiom` or hypothesis)
- `[未证缺口]` : open / unproved gap (documented, never faked with `sorry`)
-/

namespace Davenport

/-- Lightweight additive commutative group typeclass (no Mathlib dependency). -/
class AbGroup (G : Type) where
  zero : G
  add  : G → G → G
  neg  : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : G, add a b = add b a
  zero_add  : ∀ a : G, add zero a = a
  add_neg   : ∀ a : G, add a (neg a) = zero

namespace AbGroup

variable {G : Type} [AbGroup G]

@[simp] theorem add_zero (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

@[simp] theorem neg_add (a : G) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

@[simp] theorem neg_zero : neg (zero : G) = zero := by
  have h := add_neg (zero : G)
  rw [zero_add] at h
  exact h

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h' : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h'
  exact h'

theorem add_right_cancel {a b c : G} (h : add b a = add c a) : b = c := by
  apply add_left_cancel (a := a)
  rw [add_comm a b, add_comm a c]
  exact h

theorem neg_neg (a : G) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg, neg_add]

theorem neg_add_distrib (a b : G) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg]
  symm
  calc
    add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
            rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
                add_assoc (neg a) b (neg b), ← add_assoc]
    _ = add zero zero := by rw [add_neg, add_neg]
    _ = zero := by rw [zero_add]

theorem sub_eq_zero_of_eq {a b : G} (h : a = b) : add a (neg b) = zero := by
  rw [h, add_neg]

theorem eq_of_add_neg_eq_zero {a b : G} (h : add a (neg b) = zero) : a = b := by
  apply add_right_cancel (a := neg b)
  rw [h, add_neg]

end AbGroup

/-- Direct product of two additive commutative groups. -/
instance instAbGroupProd {G H : Type} [AbGroup G] [AbGroup H] : AbGroup (G × H) where
  zero := (AbGroup.zero, AbGroup.zero)
  add a b := (AbGroup.add a.1 b.1, AbGroup.add a.2 b.2)
  neg a := (AbGroup.neg a.1, AbGroup.neg a.2)
  add_assoc a b c := by
    apply Prod.ext
    · exact AbGroup.add_assoc a.1 b.1 c.1
    · exact AbGroup.add_assoc a.2 b.2 c.2
  add_comm a b := by
    apply Prod.ext
    · exact AbGroup.add_comm a.1 b.1
    · exact AbGroup.add_comm a.2 b.2
  zero_add a := by
    apply Prod.ext
    · exact AbGroup.zero_add a.1
    · exact AbGroup.zero_add a.2
  add_neg a := by
    apply Prod.ext
    · exact AbGroup.add_neg a.1
    · exact AbGroup.add_neg a.2

/-- The cyclic group `C_2 = ℤ/2ℤ`, represented by `Bool` with XOR addition. -/
abbrev C2 : Type := Bool

instance instAbGroupC2 : AbGroup C2 where
  zero := false
  add := Bool.xor
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl

/-- The cyclic group `C_p = ℤ/pℤ` for `p > 0`. -/
structure ZMod (p : Nat) where
  val : Nat
  isLt : val < p
  deriving DecidableEq, Repr

namespace ZMod

@[ext] theorem ext {p : Nat} {a b : ZMod p} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def ofNat (p : Nat) (hp : 0 < p) (n : Nat) : ZMod p :=
  ⟨n % p, Nat.mod_lt n hp⟩

def zero (p : Nat) (hp : 0 < p) : ZMod p := ⟨0, hp⟩

def add {p : Nat} (hp : 0 < p) (a b : ZMod p) : ZMod p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩

def neg {p : Nat} (hp : 0 < p) (a : ZMod p) : ZMod p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ hp⟩

def mul {p : Nat} (hp : 0 < p) (a b : ZMod p) : ZMod p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ hp⟩

def sub {p : Nat} (hp : 0 < p) (a b : ZMod p) : ZMod p :=
  add hp a (neg hp b)

theorem add_assoc {p : Nat} (hp : 0 < p) (a b c : ZMod p) :
    add hp (add hp a b) c = add hp a (add hp b c) := by
  apply ext
  simp only [add]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
      Nat.add_mod a.val, Nat.mod_eq_of_lt a.isLt]

theorem add_comm {p : Nat} (hp : 0 < p) (a b : ZMod p) :
    add hp a b = add hp b a := by
  apply ext
  simp [add, Nat.add_comm]

theorem zero_add {p : Nat} (hp : 0 < p) (a : ZMod p) :
    add hp (zero p hp) a = a := by
  apply ext
  simp [add, zero, Nat.mod_eq_of_lt a.isLt]

theorem add_neg {p : Nat} (hp : 0 < p) (a : ZMod p) :
    add hp a (neg hp a) = zero p hp := by
  apply ext
  simp only [add, neg, zero]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hle : a.val ≤ p := Nat.le_of_lt a.isLt
  rw [Nat.add_sub_cancel' hle, Nat.mod_self]

theorem mul_comm {p : Nat} (hp : 0 < p) (a b : ZMod p) :
    mul hp a b = mul hp b a := by
  apply ext
  simp [mul, Nat.mul_comm]

theorem mul_add {p : Nat} (hp : 0 < p) (a b c : ZMod p) :
    mul hp a (add hp b c) = add hp (mul hp a b) (mul hp a c) := by
  apply ext
  simp only [mul, add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]


theorem add_mul {p : Nat} (hp : 0 < p) (a b c : ZMod p) :
    mul hp (add hp a b) c = add hp (mul hp a c) (mul hp b c) := by
  rw [mul_comm, mul_add, mul_comm hp c a, mul_comm hp c b]

theorem mul_zero {p : Nat} (hp : 0 < p) (a : ZMod p) :
    mul hp a (zero p hp) = zero p hp := by
  apply ext
  simp [mul, zero]

theorem mul_neg {p : Nat} (hp : 0 < p) (a b : ZMod p) :
    mul hp a (neg hp b) = neg hp (mul hp a b) := by
  letI : AbGroup (ZMod p) := ⟨zero p hp, add hp, neg hp, add_assoc hp, add_comm hp, zero_add hp, add_neg hp⟩
  apply AbGroup.add_left_cancel (a := mul hp a b)
  change add hp (mul hp a b) (mul hp a (neg hp b)) = add hp (mul hp a b) (neg hp (mul hp a b))
  rw [← mul_add, add_neg, mul_zero, add_neg]

end ZMod

/-- `ZMod p` carries an `AbGroup` instance whenever `Fact (0 < p)` (or `NeZero p`). -/
instance instAbGroupZMod {p : Nat} [NeZero p] : AbGroup (ZMod p) where
  zero := ZMod.zero p (Nat.pos_of_ne_zero (NeZero.ne p))
  add  := ZMod.add (Nat.pos_of_ne_zero (NeZero.ne p))
  neg  := ZMod.neg (Nat.pos_of_ne_zero (NeZero.ne p))
  add_assoc := ZMod.add_assoc (Nat.pos_of_ne_zero (NeZero.ne p))
  add_comm  := ZMod.add_comm (Nat.pos_of_ne_zero (NeZero.ne p))
  zero_add  := ZMod.zero_add (Nat.pos_of_ne_zero (NeZero.ne p))
  add_neg   := ZMod.add_neg (Nat.pos_of_ne_zero (NeZero.ne p))

/-- The ambient group `C_p^2 ⊕ C_{2p}` modeled as `(C_p × C_p) × (C_2 × C_p)` for odd `p`. -/
abbrev AmbientGroup (p : Nat) : Type := (ZMod p × ZMod p) × (C2 × ZMod p)

/-- The hyperplane `H = C_p^2 ⊕ C_2` inside `AmbientGroup p`. -/
abbrev Hyperplane (p : Nat) : Type := (ZMod p × ZMod p) × C2

/-- The `C_p`-projection `π_p : H ⊕ C_p → C_p`. -/
def piP {p : Nat} (g : Hyperplane p × ZMod p) : ZMod p := g.2

/-- The `H`-projection `π_H : H ⊕ C_p → H`. -/
def piH {p : Nat} (g : Hyperplane p × ZMod p) : Hyperplane p := g.1

/-- Sum of a sequence (list) in an `AbGroup`. -/
def sumG {G : Type} [AbGroup G] (l : List G) : G :=
  l.foldr AbGroup.add AbGroup.zero

@[simp] theorem sumG_nil {G : Type} [AbGroup G] : sumG ([] : List G) = AbGroup.zero := rfl

@[simp] theorem sumG_cons {G : Type} [AbGroup G] (x : G) (xs : List G) :
    sumG (x :: xs) = AbGroup.add x (sumG xs) := rfl

theorem sumG_append {G : Type} [AbGroup G] (l₁ l₂ : List G) :
    sumG (l₁ ++ l₂) = AbGroup.add (sumG l₁) (sumG l₂) := by
  induction l₁ with
  | nil => simp [sumG, AbGroup.zero_add]
  | cons x xs ih =>
    simp [sumG_cons, ih, AbGroup.add_assoc]

theorem sumG_map_prod_fst {G H : Type} [AbGroup G] [AbGroup H] (l : List (G × H)) :
    (sumG l).1 = sumG (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumG_cons, ih, AbGroup.add]

theorem sumG_map_prod_snd {G H : Type} [AbGroup G] [AbGroup H] (l : List (G × H)) :
    (sumG l).2 = sumG (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumG_cons, ih, AbGroup.add]

theorem sumG_map_hom {G H : Type} [AbGroup G] [AbGroup H] (f : G → H)
    (hzero : f AbGroup.zero = AbGroup.zero)
    (hadd : ∀ a b, f (AbGroup.add a b) = AbGroup.add (f a) (f b))
    (l : List G) :
    sumG (l.map f) = f (sumG l) := by
  induction l with
  | nil => simp [hzero]
  | cons x xs ih => simp [sumG_cons, ih, hadd]

theorem sumG_replicate_zero {G : Type} [AbGroup G] (n : Nat) :
    sumG (List.replicate n (AbGroup.zero : G)) = AbGroup.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, sumG_cons, ih]

theorem sumG_map_const {G : Type} [AbGroup G] (g : G) (n : Nat) :
    sumG (List.replicate n g) = Nat.rec AbGroup.zero (fun _ acc => AbGroup.add g acc) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, sumG_cons, ih]

/-- A sequence `S` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSum {G : Type} [AbGroup G] (S : List G) : Prop :=
  ∃ U : List G, List.Sublist U S ∧ U ≠ [] ∧ sumG U = AbGroup.zero

/-- A sequence `S` is zero-sum-free (ZSF). -/
def IsZeroSumFree {G : Type} [AbGroup G] (S : List G) : Prop :=
  ¬ HasNonemptyZeroSum S

/-- The set `Σ(S)` of all nonempty subsequence sums of `S`. -/
def SigmaSet {G : Type} [AbGroup G] (S : List G) (g : G) : Prop :=
  ∃ U : List G, List.Sublist U S ∧ U ≠ [] ∧ sumG U = g

/-- `D(G) ≤ d` means every sequence of length `≥ d` in `G` has a nonempty zero-sum. -/
def DavenportLe (G : Type) [AbGroup G] (d : Nat) : Prop :=
  ∀ S : List G, S.length ≥ d → HasNonemptyZeroSum S

/-- Exact Davenport constant characterization: `D(G) = d`. -/
def IsDavenportConstant (G : Type) [AbGroup G] (d : Nat) : Prop :=
  DavenportLe G d ∧ (∃ S : List G, S.length + 1 = d ∧ IsZeroSumFree S)

/-- `SubseqPartition S A B` splits every element of `S` into either `A` or `B`. -/
inductive SubseqPartition {α : Type} : List α → List α → List α → Prop where
  | nil : SubseqPartition [] [] []
  | left  {x : α} {xs a b : List α} : SubseqPartition xs a b → SubseqPartition (x :: xs) (x :: a) b
  | right {x : α} {xs a b : List α} : SubseqPartition xs a b → SubseqPartition (x :: xs) a (x :: b)

theorem SubseqPartition.sublist_left {α : Type} {S A B : List α}
    (h : SubseqPartition S A B) : List.Sublist A S := by
  induction h with
  | nil => exact List.Sublist.slnil
  | left _ ih => exact List.Sublist.cons_cons _ ih
  | right _ ih => exact List.Sublist.cons _ ih

theorem SubseqPartition.sublist_right {α : Type} {S A B : List α}
    (h : SubseqPartition S A B) : List.Sublist B S := by
  induction h with
  | nil => exact List.Sublist.slnil
  | left _ ih => exact List.Sublist.cons _ ih
  | right _ ih => exact List.Sublist.cons_cons _ ih

theorem SubseqPartition.length_eq {α : Type} {S A B : List α}
    (h : SubseqPartition S A B) : A.length + B.length = S.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp; omega
  | right _ ih => simp; omega

theorem SubseqPartition.sumG_eq {G : Type} [AbGroup G] {S A B : List G}
    (h : SubseqPartition S A B) : sumG S = AbGroup.add (sumG A) (sumG B) := by
  induction h with
  | nil => simp
  | left _ ih =>
    simp [sumG_cons, ih, AbGroup.add_assoc]
  | @right x xs a b _ ih =>
    simp only [sumG_cons, ih]
    rw [AbGroup.add_comm (sumG a) (sumG b), ← AbGroup.add_assoc,
        AbGroup.add_comm (AbGroup.add x (sumG b)) (sumG a)]

/-- Pairwise disjoint nonempty zero-sum subsequences inside `S`. -/
inductive DisjointZeroSums {G : Type} [AbGroup G] : Nat → List G → Prop where
  | zero (S : List G) : DisjointZeroSums 0 S
  | succ {k : Nat} {S U Rest : List G} :
      SubseqPartition S U Rest →
      U ≠ [] →
      sumG U = AbGroup.zero →
      DisjointZeroSums k Rest →
      DisjointZeroSums (k + 1) S

/-- `zMaxLe S k` states that `S` contains no `k + 1` pairwise disjoint nonempty zero-sums. -/
def zMaxLe {G : Type} [AbGroup G] (S : List G) (k : Nat) : Prop :=
  ¬ DisjointZeroSums (k + 1) S

/-- Hyperplane width `w(S) = |T|` for a sequence partitioned as `S_0 ⊆ H` and `T = S \ H`. -/
def hyperplaneWidth {α β : Type} (_S0 : List α) (T : List β) : Nat := T.length

/-- Sublist of a permutation of `l₁ ++ l₂` from `List.Sublist U l₁` and `V <+ l₂` preserves zero-sum existence. -/
theorem hasNonemptyZeroSum_append_of_left {G : Type} [AbGroup G] {A B : List G}
    (h : HasNonemptyZeroSum A) : HasNonemptyZeroSum (A ++ B) := by
  rcases h with ⟨U, hsub, hne, hsum⟩
  exact ⟨U, List.Sublist.append hsub (List.nil_sublist B) |> (by simpa using ·), hne, hsum⟩

theorem hasNonemptyZeroSum_append_of_right {G : Type} [AbGroup G] {A B : List G}
    (h : HasNonemptyZeroSum B) : HasNonemptyZeroSum (A ++ B) := by
  rcases h with ⟨U, hsub, hne, hsum⟩
  exact ⟨U, (List.nil_sublist A).append hsub |> (by simpa using ·), hne, hsum⟩

theorem isZeroSumFree_of_sublist {G : Type} [AbGroup G] {S T : List G}
    (hsub : List.Sublist T S) (hz : IsZeroSumFree S) : IsZeroSumFree T := by
  intro ⟨U, hU, hne, hsum⟩
  exact hz ⟨U, hU.trans hsub, hne, hsum⟩

theorem isZeroSumFree_of_map_injective_hom {G H : Type} [AbGroup G] [AbGroup H]
    (f : G → H)
    (hzero : f AbGroup.zero = AbGroup.zero)
    (hadd : ∀ a b, f (AbGroup.add a b) = AbGroup.add (f a) (f b))
    (hinj : ∀ a b, f a = f b → a = b)
    (S : List G) :
    IsZeroSumFree (S.map f) ↔ IsZeroSumFree S := by
  constructor
  · intro hz ⟨U, hU, hne, hsum⟩
    apply hz
    refine ⟨U.map f, hU.map f, ?_, ?_⟩
    · intro hnil; exact hne (List.map_eq_nil_iff.mp hnil)
    · rw [sumG_map_hom f hzero hadd U, hsum, hzero]
  · intro hz hns
    rcases hns with ⟨V, hV, hne, hsum⟩
    have ⟨U, hU, hmap⟩ : ∃ U : List G, List.Sublist U S ∧ U.map f = V := by
      clear hne hsum hz
      induction S generalizing V with
      | nil =>
        cases hV
        exact ⟨[], List.Sublist.slnil, rfl⟩
      | cons x xs ih =>
        cases hV with
        | cons _ hV' =>
          rcases ih _ hV' with ⟨U, hU, rfl⟩
          exact ⟨U, List.Sublist.cons x hU, rfl⟩
        | cons_cons _ hV' =>
          rcases ih _ hV' with ⟨U, hU, rfl⟩
          exact ⟨x :: U, List.Sublist.cons_cons x hU, rfl⟩
    apply hz
    refine ⟨U, hU, ?_, ?_⟩
    · intro hnil; apply hne; rw [← hmap, hnil]; rfl
    · apply hinj
      rw [← sumG_map_hom f hzero hadd U, hmap, hsum, hzero]

/-! ### Core Pigeonhole Principle and `D(C_p) ≤ p` `[已严格证明]` -/

/-- Pure core Lean 4 pigeonhole principle: no map `Fin (n + 1) → Fin n` is injective. -/
theorem exists_eq_of_fin_succ_to_fin : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i < j ∧ f i = f j
  | 0, f => nomatch (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f => by
    by_cases h : ∃ i : Fin (n + 1), f i.castSucc = f (Fin.last (n + 1))
    · rcases h with ⟨i, hi⟩
      exact ⟨i.castSucc, Fin.last (n + 1), i.isLt, hi⟩
    · have hne : ∀ i : Fin (n + 1), f i.castSucc ≠ f (Fin.last (n + 1)) := by
        intro i hi; exact h ⟨i, hi⟩
      let target := f (Fin.last (n + 1))
      let g : Fin (n + 1) → Fin n := fun i =>
        let v := (f i.castSucc).val
        if hlt : v < target.val then
          ⟨v, by omega⟩
        else
          ⟨v - 1, by
            have hneq : v ≠ target.val := fun hv => hne i (Fin.ext hv)
            have hbound : v < n + 1 := (f i.castSucc).isLt
            omega⟩
      rcases exists_eq_of_fin_succ_to_fin g with ⟨i, j, hij, hg⟩
      refine ⟨i.castSucc, j.castSucc, hij, ?_⟩
      apply Fin.ext
      have hgval : (g i).val = (g j).val := congrArg Fin.val hg
      dsimp [g] at hgval
      have hni : (f i.castSucc).val ≠ target.val := fun hv => hne i (Fin.ext hv)
      have hnj : (f j.castSucc).val ≠ target.val := fun hv => hne j (Fin.ext hv)
      split at hgval <;> split at hgval <;> dsimp at hgval <;> omega

/-- Prefix sum of the first `k` elements of `l`. -/
def prefixSum {G : Type} [AbGroup G] (l : List G) (k : Nat) : G :=
  sumG (l.take k)

theorem take_eq_take_append_slice {α : Type} (l : List α) {i j : Nat} (hij : i ≤ j) :
    l.take j = l.take i ++ (l.take j).drop i := by
  have h1 : (l.take j).take i = l.take i := by
    rw [List.take_take, Nat.min_eq_left hij]
  calc
    l.take j = (l.take j).take i ++ (l.take j).drop i := (List.take_append_drop i (l.take j)).symm
    _ = l.take i ++ (l.take j).drop i := by rw [h1]

theorem slice_sublist {α : Type} (l : List α) (i j : Nat) :
    List.Sublist ((l.take j).drop i) l :=
  (List.drop_sublist i (l.take j)).trans (List.take_sublist j l)

theorem slice_ne_nil {α : Type} (l : List α) {i j : Nat} (hij : i < j) (hj : j ≤ l.length) :
    (l.take j).drop i ≠ [] := by
  intro hnil
  have hlen : ((l.take j).drop i).length = 0 := by rw [hnil]; rfl
  simp [List.length_drop, List.length_take, Nat.min_eq_left hj] at hlen
  omega

/-- `[已严格证明]` **Pigeonhole Bound `D(C_p) ≤ p`**:
Every sequence of length `≥ p` in `ZMod p` contains a nonempty zero-sum subsequence. -/
theorem pigeonhole_zero_sum_Cp {p : Nat} (hp : 0 < p) :
    ∀ (T : List (ZMod p)), T.length ≥ p →
      ∃ U : List (ZMod p), List.Sublist U T ∧ U ≠ [] ∧
        U.foldr (ZMod.add hp) (ZMod.zero p hp) = ZMod.zero p hp := by
  intro T hlen
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let pref : Fin (p + 1) → Fin p := fun k => ⟨(prefixSum T k.val).val, (prefixSum T k.val).isLt⟩
  rcases exists_eq_of_fin_succ_to_fin pref with ⟨i, j, hij, hpref⟩
  have hsum_eq : prefixSum T i.val = prefixSum T j.val := ZMod.ext (congrArg Fin.val hpref)
  let U := (T.take j.val).drop i.val
  have hj_le : j.val ≤ T.length := by have := j.isLt; omega
  refine ⟨U, slice_sublist T i.val j.val, slice_ne_nil T hij hj_le, ?_⟩
  have hsplit : prefixSum T j.val = AbGroup.add (prefixSum T i.val) (sumG U) := by
    simp only [prefixSum]
    rw [take_eq_take_append_slice T (Nat.le_of_lt hij), sumG_append]
  have hcancel : AbGroup.add (prefixSum T i.val) (sumG U) = AbGroup.add (prefixSum T i.val) AbGroup.zero := by
    rw [← hsplit, hsum_eq, AbGroup.add_zero]
  exact AbGroup.add_left_cancel hcancel

/-- `[已严格证明]` `D(C_p) ≤ p` in `AbGroup` form. -/
theorem davenport_Cp_le (p : Nat) [NeZero p] : DavenportLe (ZMod p) p := by
  intro T hlen
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact pigeonhole_zero_sum_Cp hp T hlen

end Davenport
