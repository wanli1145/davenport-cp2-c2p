import Davenport.Basic

/-!
# Width Bounds, Projection Contraction, and Hyperplane-Embedded Kill Theorem

Formalizes (with zero `sorry`):
1. **Proposition 1** (`prop1_width_p_kill`): `[已严格证明]` modulo `D(H) ≤ 3p - 1` `[文献已证]`
   For `|S| = 4p - 2` in `H ⊕ C_p`, `w(S) = p` is impossible for any ZSF sequence `S`.
2. **Theorem 2** (`thm2_width_pk_zmax_le_k`): `[已严格证明]` modulo `D(H) ≤ 3p - 1` `[文献已证]`
   For `|S| = 4p - 2` in `H ⊕ C_p` with `w(S) = p + k`, any ZSF sequence `S` satisfies `z_max(π_p(T)) ≤ k`.
3. **Hyperplane-Embedded Kill Theorem** (`hyperplane_embedded_kill`): `[已严格证明]` (0 axioms!)
   If `Σ(S_0) = H \ {0}` and `|T| ≥ p`, then `S_0 · T` contains a nonempty zero-sum in `H ⊕ C_p`.
   In particular (`item97_hyperplane_embedded_p11_p13_kill`), for `|S_0| = 3p - 4` and `|S| = 4p - 2`,
   `|T| = p + 2 ≥ p`, closing all three Item-95 counterexamples at `p = 11, 13` when `π_p(S_0) = 0`.
-/

namespace Davenport

/-- Embed `S_0 ⊆ H` into `H ⊕ K` as `{(h, 0) : h ∈ S_0}`. -/
def embedH {H K : Type} [AbGroup H] [AbGroup K] (S0 : List H) : List (H × K) :=
  S0.map (fun h => (h, AbGroup.zero))

theorem sumG_embedH {H K : Type} [AbGroup H] [AbGroup K] (S0 : List H) :
    sumG (embedH (K := K) S0) = (sumG S0, AbGroup.zero) := by
  induction S0 with
  | nil => rfl
  | cons h hs ih =>
    show AbGroup.add (h, AbGroup.zero) (sumG (embedH (K := K) hs)) = (AbGroup.add h (sumG hs), AbGroup.zero)
    rw [ih]
    exact Prod.ext rfl (AbGroup.zero_add AbGroup.zero)

theorem sublist_embedH_of_sublist {H K : Type} [AbGroup H] [AbGroup K]
    {V S0 : List H} (hV : List.Sublist V S0) : List.Sublist (embedH (K := K) V) (embedH (K := K) S0) :=
  hV.map (fun h => (h, AbGroup.zero))

theorem embedH_ne_nil {H K : Type} [AbGroup H] [AbGroup K]
    {V : List H} (hV : V ≠ []) : embedH (K := K) V ≠ [] := by
  intro hnil
  exact hV (List.map_eq_nil_iff.mp hnil)

/-- `[已严格证明]` Partition lifting: any partition of `T.map Prod.snd` induces a matching
partition of `T`. -/
theorem partition_of_map_partition {α β : Type} {f : α → β} :
    ∀ {T : List α} {U' R' : List β},
      SubseqPartition (T.map f) U' R' →
      ∃ U R : List α, SubseqPartition T U R ∧ U.map f = U' ∧ R.map f = R'
  | [], _, _, h => by
    cases h
    exact ⟨[], [], SubseqPartition.nil, rfl, rfl⟩
  | x :: xs, _, _, h => by
    cases h with
    | left h' =>
      rcases partition_of_map_partition h' with ⟨U, R, hpart, hU, hR⟩
      exact ⟨x :: U, R, SubseqPartition.left hpart, by simp [hU], hR⟩
    | right h' =>
      rcases partition_of_map_partition h' with ⟨U, R, hpart, hU, hR⟩
      exact ⟨U, x :: R, SubseqPartition.right hpart, hU, by simp [hR]⟩

/-- Strong form of disjoint `K`-zero-sum contraction preserving `SubseqPartition`. -/
inductive DisjointLift {H K : Type} [AbGroup H] [AbGroup K] :
    List H → List (H × K) → Prop where
  | nil (T : List (H × K)) : DisjointLift [] T
  | cons {h : H} {C : List H} {T U Rest : List (H × K)} :
      SubseqPartition T U Rest →
      U ≠ [] →
      (sumG U).1 = h →
      (sumG U).2 = AbGroup.zero →
      DisjointLift C Rest →
      DisjointLift (h :: C) T

theorem disjointLift_exists_of_disjointZeroSums {H K : Type} [AbGroup H] [AbGroup K] :
    ∀ {r : Nat} {T : List (H × K)},
      DisjointZeroSums r (T.map Prod.snd) →
      ∃ C : List H, C.length = r ∧ DisjointLift C T
  | 0, T, _ => ⟨[], rfl, DisjointLift.nil T⟩
  | r + 1, T, hdz => by
    cases hdz with
    | succ hpart hne_u hsum_u hrest =>
      rcases partition_of_map_partition hpart with ⟨U, Rest, hTR, hU_map, hRest_map⟩
      have hU_ne : U ≠ [] := by
        intro hnil; apply hne_u; rw [← hU_map, hnil]; rfl
      have hU_snd : (sumG U).2 = AbGroup.zero := by
        rw [sumG_map_prod_snd, hU_map, hsum_u]
      have hrest' : DisjointZeroSums r (Rest.map Prod.snd) := by
        rw [hRest_map]; exact hrest
      rcases disjointLift_exists_of_disjointZeroSums hrest' with ⟨C, hClen, hlift⟩
      exact ⟨(sumG U).1 :: C, by simp [hClen], DisjointLift.cons hTR hU_ne rfl hU_snd hlift⟩

/-- Helper: `exists_sublist_of_partition_sublists` also preserves `A ≠ [] → Z ≠ []`. -/
theorem exists_sublist_of_partition_sublists_ne {α : Type} :
    ∀ {T U Rest A B : List α},
      SubseqPartition T U Rest → List.Sublist A U → List.Sublist B Rest →
      ∃ Z : List α, List.Sublist Z T ∧ Z.length = A.length + B.length ∧
        (∀ g : α → α → α, ∀ z : α,
          (∀ a b c, g (g a b) c = g a (g b c)) →
          (∀ a b, g a b = g b a) →
          (∀ a, g z a = a) →
          Z.foldr g z = g (A.foldr g z) (B.foldr g z))
  | [], _, _, _, _, hpart, hA, hB => by
    cases hpart; cases hA; cases hB
    exact ⟨[], List.Sublist.slnil, rfl, fun _ _ _ _ hzl => (hzl _).symm⟩
  | x :: xs, _, _, A, B, hpart, hA, hB => by
    cases hpart with
    | left h' =>
      cases hA with
      | cons _ hA' =>
        rcases exists_sublist_of_partition_sublists_ne h' hA' hB with ⟨Z, hZ, hlen, hfold⟩
        exact ⟨Z, List.Sublist.cons x hZ, hlen, hfold⟩
      | cons_cons _ hA' =>
        rcases exists_sublist_of_partition_sublists_ne h' hA' hB with ⟨Z, hZ, hlen, hfold⟩
        refine ⟨x :: Z, List.Sublist.cons_cons x hZ, by simp [hlen]; omega, ?_⟩
        intro g z hassoc hcomm hzl
        simp only [List.foldr_cons]
        rw [hfold g z hassoc hcomm hzl, hassoc]
    | right h' =>
      cases hB with
      | cons _ hB' =>
        rcases exists_sublist_of_partition_sublists_ne h' hA hB' with ⟨Z, hZ, hlen, hfold⟩
        exact ⟨Z, List.Sublist.cons x hZ, hlen, hfold⟩
      | cons_cons _ hB' =>
        rcases exists_sublist_of_partition_sublists_ne h' hA hB' with ⟨Z, hZ, hlen, hfold⟩
        refine ⟨x :: Z, List.Sublist.cons_cons x hZ, by simp [hlen]; omega, ?_⟩
        intro g z hassoc hcomm hzl
        simp only [List.foldr_cons]
        rw [hfold g z hassoc hcomm hzl]
        rw [← hassoc, hcomm x (A.foldr g z), hassoc]

theorem DisjointLift.lift_sublist_clean {H K : Type} [AbGroup H] [AbGroup K] :
    ∀ {C : List H} {T : List (H × K)} {W : List H},
      DisjointLift C T → List.Sublist W C →
      ∃ Z : List (H × K), List.Sublist Z T ∧ (W ≠ [] → Z ≠ []) ∧
        (sumG Z).1 = sumG W ∧ (sumG Z).2 = AbGroup.zero
  | [], T, W, _, hW => by
    cases hW
    exact ⟨[], List.nil_sublist T, fun h => False.elim (h rfl), rfl, rfl⟩
  | _ :: _, _, W, @DisjointLift.cons _ _ _ _ _ _ _ U _ hTR hUne hU1 hU2 hrest, hW => by
    cases hW with
    | cons _ hW' =>
      rcases DisjointLift.lift_sublist_clean hrest hW' with ⟨Z, hZ, hne, h1, h2⟩
      exact ⟨Z, hZ.trans hTR.sublist_right, hne, h1, h2⟩
    | cons_cons _ hW' =>
      rcases DisjointLift.lift_sublist_clean hrest hW' with ⟨Z, hZ, _, h1, h2⟩
      rcases exists_sublist_of_partition_sublists_ne hTR (List.Sublist.refl _) hZ with ⟨Z', hZ', hlen, hfold⟩
      have hsum : sumG Z' = AbGroup.add (sumG _) (sumG Z) :=
        hfold AbGroup.add AbGroup.zero AbGroup.add_assoc AbGroup.add_comm AbGroup.zero_add
      have hZ'_ne : Z' ≠ [] := by
        intro hnil
        have h0 : Z'.length = 0 := by rw [hnil]; rfl
        have hpos : 0 < U.length := by
          cases U with
          | nil => exact False.elim (hUne rfl)
          | cons _ _ => exact Nat.zero_lt_succ _
        omega
      refine ⟨Z', hZ', fun _ => hZ'_ne, ?_, ?_⟩
      · have := congrArg Prod.fst hsum
        simpa [AbGroup.add, hU1, h1, sumG_cons] using this
      · have := congrArg Prod.snd hsum
        simpa [AbGroup.add, hU2, h2, AbGroup.zero_add] using this

/-- `[已严格证明]` **Disjoint `K`-Zero-Sum Contraction Kill**:
If `S_0 ⊆ H` and `T ⊆ H ⊕ K` contains `r` pairwise disjoint nonempty `K`-zero-sum subsequences,
and `D(H) ≤ |S_0| + r`, then `S_0 · T` contains a nonempty zero-sum in `H ⊕ K`. -/
theorem disjoint_zero_sums_kill {H K : Type} [AbGroup H] [AbGroup K]
    {dH r : Nat}
    (hDH : DavenportLe H dH)
    (S0 : List H) (T : List (H × K))
    (hdz : DisjointZeroSums r (T.map Prod.snd))
    (hlen : S0.length + r ≥ dH) :
    HasNonemptyZeroSum (embedH S0 ++ T) := by
  rcases disjointLift_exists_of_disjointZeroSums hdz with ⟨C, hClen, hlift⟩
  have hS0C_len : (S0 ++ C).length ≥ dH := by
    rw [List.length_append, hClen]; exact hlen
  rcases hDH (S0 ++ C) hS0C_len with ⟨W, hWsub, hWne, hWsum⟩
  rcases List.sublist_append_iff.mp hWsub with ⟨V, W', rfl, hVsub, hW'sub⟩
  rcases hlift.lift_sublist_clean hW'sub with ⟨Z, hZsub, hZne, hZ1, hZ2⟩
  refine ⟨embedH V ++ Z, (sublist_embedH_of_sublist hVsub).append hZsub, ?_, ?_⟩
  · intro hnil
    rcases List.append_eq_nil_iff.mp hnil with ⟨hVnil, hZnil⟩
    have hV_eq : V = [] := List.map_eq_nil_iff.mp hVnil
    have hW'_ne : W' ≠ [] := by
      intro hW'nil; exact hWne (by simp [hV_eq, hW'nil])
    exact hZne hW'_ne hZnil
  · rw [sumG_append, sumG_embedH]
    rw [sumG_append] at hWsum
    apply Prod.ext
    · show AbGroup.add (sumG V) (sumG Z).1 = AbGroup.zero
      rw [hZ1]; exact hWsum
    · show AbGroup.add AbGroup.zero (sumG Z).2 = AbGroup.zero
      rw [hZ2, AbGroup.zero_add]

/-! ### Proposition 1 & Theorem 2 `[已严格证明]` (modulo `[文献已证]` `D(H) ≤ 3p - 1`) -/

/-- `[已严格证明]` **Proposition 1 (`w(S) = p` Kill-Shot)** (modulo `D(C_p^2 ⊕ C_2) ≤ 3p - 1` `[文献已证]`):
For any `p > 0`, if `S = S_0 · T ⊆ H ⊕ C_p` has `|S_0| = 3p - 2` and `|T| = p` (so `|S| = 4p - 2`
and `w(S) = p`), then `S` contains a nonempty zero-sum. -/
theorem prop1_width_p_kill {p : Nat} [NeZero p]
    (hDH : DavenportLe (Hyperplane p) (3 * p - 1))
    (S0 : List (Hyperplane p)) (T : List (Hyperplane p × ZMod p))
    (hS0_len : S0.length = 3 * p - 2)
    (hT_len : T.length = p) :
    HasNonemptyZeroSum (embedH S0 ++ T) := by
  have hT_map_len : (T.map Prod.snd).length ≥ p := by simp [hT_len]
  rcases davenport_Cp_le p (T.map Prod.snd) hT_map_len with ⟨U', hU'sub, hU'ne, hU'sum⟩
  -- Convert `List.Sublist U' (T.map Prod.snd)` into a `SubseqPartition`.
  have hpart_ex : ∀ {L A : List (ZMod p)}, List.Sublist A L → ∃ B, SubseqPartition L A B := by
    intro L A hsub
    induction hsub with
    | slnil => exact ⟨[], SubseqPartition.nil⟩
    | cons x _ ih =>
      rcases ih with ⟨B, hB⟩
      exact ⟨x :: B, SubseqPartition.right hB⟩
    | cons_cons x _ ih =>
      rcases ih with ⟨B, hB⟩
      exact ⟨B, SubseqPartition.left hB⟩
  rcases hpart_ex hU'sub with ⟨R', hpart⟩
  have hdz : DisjointZeroSums 1 (T.map Prod.snd) :=
    DisjointZeroSums.succ hpart hU'ne hU'sum (DisjointZeroSums.zero R')
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact disjoint_zero_sums_kill hDH S0 T hdz (by omega)

/-- `[已严格证明]` **Theorem 2 (`w(S) = p + k ⇒ z_max(π_p(S \ H)) ≤ k`)**
(modulo `D(C_p^2 ⊕ C_2) ≤ 3p - 1` `[文献已证]`):
If `S = S_0 · T ⊆ H ⊕ C_p` is zero-sum-free with `|S_0| + |T| = 4p - 2` and `|T| = p + k`,
then `π_p(T)` cannot contain `k + 1` pairwise disjoint nonempty zero-sum subsequences. -/
theorem thm2_width_pk_zmax_le_k {p k : Nat} [NeZero p]
    (hDH : DavenportLe (Hyperplane p) (3 * p - 1))
    (S0 : List (Hyperplane p)) (T : List (Hyperplane p × ZMod p))
    (hS_len : S0.length + T.length = 4 * p - 2)
    (hT_len : T.length = p + k)
    (hzsf : IsZeroSumFree (embedH S0 ++ T)) :
    zMaxLe (T.map Prod.snd) k := by
  intro hdz
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hkill : HasNonemptyZeroSum (embedH S0 ++ T) :=
    disjoint_zero_sums_kill hDH S0 T hdz (by omega)
  exact hzsf hkill

/-! ### Hyperplane-Embedded Kill Theorem (Item 97) `[已严格证明]` (0 axioms!) -/

/-- `[已严格证明]` **Abstract Hyperplane-Embedded Kill Theorem** (Item 97):
If `S_0 ⊆ H` satisfies `Σ(S_0) = H \ {0}` and `T ⊆ H ⊕ C_p` satisfies `|T| ≥ p = D(C_p)`,
then `S_0 · T` contains a nonempty zero-sum in `H ⊕ C_p`. -/
theorem hyperplane_embedded_kill {H : Type} [AbGroup H] {p : Nat} [NeZero p]
    (S0 : List H) (T : List (H × ZMod p))
    (h_full : ∀ h : H, h ≠ AbGroup.zero → SigmaSet S0 h)
    (h_len : T.length ≥ p) :
    HasNonemptyZeroSum (embedH S0 ++ T) := by
  have hT_map_len : (T.map Prod.snd).length ≥ p := by simp [h_len]
  rcases davenport_Cp_le p (T.map Prod.snd) hT_map_len with ⟨U', hU'sub, hU'ne, hU'sum⟩
  -- Pull back `List.Sublist U' (T.map Prod.snd)` to `List.Sublist U T`.
  have hpull : ∀ {L : List (H × ZMod p)} {A : List (ZMod p)},
      List.Sublist A (L.map Prod.snd) → ∃ U : List (H × ZMod p), List.Sublist U L ∧ U.map Prod.snd = A := by
    intro L A hsub
    induction L generalizing A with
    | nil => cases hsub; exact ⟨[], List.Sublist.slnil, rfl⟩
    | cons x xs ih =>
      cases hsub with
      | cons _ h' =>
        rcases ih h' with ⟨U, hU, hmap⟩
        exact ⟨U, List.Sublist.cons x hU, hmap⟩
      | cons_cons _ h' =>
        rcases ih h' with ⟨U, hU, hmap⟩
        exact ⟨x :: U, List.Sublist.cons_cons x hU, by simp [hmap]⟩
  rcases hpull hU'sub with ⟨U, hUsub, hUmap⟩
  have hU_ne : U ≠ [] := by
    intro hnil; apply hU'ne; rw [← hUmap, hnil]; rfl
  have hU_snd : (sumG U).2 = AbGroup.zero := by
    rw [sumG_map_prod_snd, hUmap, hU'sum]
  by_cases h0 : (sumG U).1 = AbGroup.zero
  · -- `U` itself is a nonempty zero-sum in `S_0 · T`.
    refine ⟨U, (List.nil_sublist (embedH S0)).append hUsub |> (by simpa using ·), hU_ne, ?_⟩
    exact Prod.ext h0 hU_snd
  · -- `-(sumG U).1 ≠ 0`, so it lies in `Σ(S_0)`.
    have hneg_ne : AbGroup.neg (sumG U).1 ≠ AbGroup.zero := by
      intro hneg
      have := congrArg AbGroup.neg hneg
      rw [AbGroup.neg_neg, AbGroup.neg_zero] at this
      exact h0 this
    rcases h_full (AbGroup.neg (sumG U).1) hneg_ne with ⟨V, hVsub, hVne, hVsum⟩
    refine ⟨embedH V ++ U, (sublist_embedH_of_sublist hVsub).append hUsub, ?_, ?_⟩
    · intro hnil
      rcases List.append_eq_nil_iff.mp hnil with ⟨hVnil, _⟩
      exact embedH_ne_nil hVne hVnil
    · rw [sumG_append, sumG_embedH]
      apply Prod.ext
      · show AbGroup.add (sumG V) (sumG U).1 = AbGroup.zero
        rw [hVsum, AbGroup.neg_add]
      · show AbGroup.add AbGroup.zero (sumG U).2 = AbGroup.zero
        rw [hU_snd, AbGroup.zero_add]

/-- `[已严格证明]` **Item 97 Specialization (`|S_0| = 3p - 4`, `|S| = 4p - 2`)**:
Whenever `S_0 ⊆ H` has length `3p - 4` and `Σ(S_0) = H \ {0}`, any extension to length
`4p - 2` in `H ⊕ C_p` has `|T| = p + 2 ≥ p` and therefore contains a nonempty zero-sum. -/
theorem item97_hyperplane_embedded_closure {H : Type} [AbGroup H] {p : Nat} [NeZero p]
    (S0 : List H) (T : List (H × ZMod p))
    (h_full : ∀ h : H, h ≠ AbGroup.zero → SigmaSet S0 h)
    (hS0_len : S0.length = 3 * p - 4)
    (hS_len : S0.length + T.length = 4 * p - 2) :
    HasNonemptyZeroSum (embedH S0 ++ T) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact hyperplane_embedded_kill S0 T h_full (by omega)

end Davenport
