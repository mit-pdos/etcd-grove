/-
Lean-first (no Rocq counterpart).

# The vocabulary of `HistoryRevs`' spec (k8s-dist K9, `notes/k8s-dist-k9.md` §2.7)

- `rvPatL`, `rvOfMsgL msg`: `rvOfMsg(msg)`: on a message starting with `preRVHeadL` (`preMsgL`'s
  resource-version branch), the resource version after the first occurrence of
  `"ResourceVersion in object meta: "` in `msg` (`parseRV`, `rvFindL`); otherwise `0`;
- `rvOfMsgL_preMsgL`: on a failed resource-version precondition's message (`preMsgL`, its RV branch),
  `rvOfMsg` reads the object's resource version back, when the precondition's string is shorter than
  the pattern (the generator's is a `rvString`: 0 or 8 bytes);
- `rvOfMsgL_preMsgL_uid`, `rvOfMsgL_preMsgL_rv`, `rvOfMsgL_preMsgL_cases`: on the UID branch `rvOfMsg`
  is `0` (K10-23), so on any precondition message, whatever its precondition string, it is `0` or the
  object's revision (K10-25); `preMsgL_rv_eq`: equal resource-version messages name equal revisions;
- `decItemRVsL_encItemsL`: when the items `encItemsL os` decode at all (and their encoding is shorter
  than `2^64`), `decodeItemRVs` gives `os`' resource versions (the framing carries them);
- `HistOpOk x y`: what `HistoryRevs` needs of one operation to name every revision `OpAnchors` asks
  for (both facts above's premises).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SharedLand

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section pure
variable [GooseExts]

/-- `rvOfMsg`'s pattern. -/
def rvPatL : GoString := go!"ResourceVersion in object meta: "

/-- `rvOfMsg`'s loop: the revision after the pattern's first occurrence, or `0`. -/
def rvFindL (msg : GoString) : w64 :=
  match (List.range msg.length).find? (fun i => decide (rvPatL <+: msg.drop i)) with
  | none => 0
  | some i => (parseRVD (msg.drop (i + rvPatL.length))).getD 0

/-- `preMsgL`'s fixed prefix on the resource-version branch. -/
abbrev preRVHeadL : GoString := go!"Precondition failed: ResourceVersion in precondition: "

/-- `rvOfMsg(msg)`: on a message starting with the resource-version branch's prefix, the revision
after the pattern's first occurrence (`rvFindL`); otherwise `0` (K10-22: a UID message may hold the
pattern inside the stored UID). -/
def rvOfMsgL (msg : GoString) : w64 :=
  if preRVHeadL <+: msg then rvFindL msg else 0

/-- A prefix of `A ++ B` agrees with `A` where both are defined. -/
theorem zip_eq_of_prefix_append {α : Type} [DecidableEq α] :
    ∀ (A B pat : List α), pat <+: A ++ B → ∀ q ∈ A.zip pat, q.1 = q.2
  | [], _, _, _, q, hq => by simp at hq
  | _ :: _, _, [], _, q, hq => by simp at hq
  | a :: A, B, p :: pat, h, q, hq => by
    rw [List.cons_append, List.cons_prefix_cons] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1.symm
    · exact zip_eq_of_prefix_append A B pat h.2 q hq

theorem preRVHead_noPat : ∀ j < preRVHeadL.length,
    ∃ q ∈ (preRVHeadL.drop j).zip rvPatL, q.1 ≠ q.2 := by decide

theorem rvPat_noComma : ∀ b ∈ rvPatL, b ≠ (go!",").head! := by decide

theorem sep_noPat : ∃ q ∈ ((go!", ").drop 1).zip rvPatL, q.1 ≠ q.2 := by decide

theorem rvPatL_length : rvPatL.length = 32 := rfl

/-- The pattern does not start in a string shorter than it followed by `", "`. -/
theorem not_rvPat_prefix_comma (L R : GoString) (hL : L.length < rvPatL.length) :
    ¬ rvPatL <+: L ++ (go!", " ++ R) := by
  intro h
  have := h.getElem hL
  rw [List.getElem_append_right (Nat.le_refl _)] at this
  simp only [Nat.sub_self] at this
  exact rvPat_noComma _ (List.getElem_mem _) (by rw [this]; rfl)

/-- **`rvOfMsg` reads back a failed resource-version precondition's object revision.** -/
theorem rvOfMsgL_preMsgL (x : Input) (o : Obj) (hl : x.PreRV'.length < rvPatL.length)
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false) :
    rvOfMsgL (preMsgL x o) = o.ResourceVersion' := by
  have hmsg : preMsgL x o =
      preRVHeadL ++ (x.PreRV' ++ (go!", " ++ (rvPatL ++ rvStr o.ResourceVersion'))) := by
    simp only [preMsgL, hb, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rfl
  have hH : preRVHeadL.length = 54 := rfl
  have hC : (go!", ").length = 2 := rfl
  have hk : (preMsgL x o).drop (preRVHeadL.length + x.PreRV'.length + 2) =
      rvPatL ++ rvStr o.ResourceVersion' := by
    rw [hmsg, ← List.append_assoc, ← List.append_assoc]
    exact List.drop_left' (by simp only [List.length_append, hC])
  unfold rvOfMsgL
  simp only [show preRVHeadL <+: preMsgL x o by rw [hmsg]; exact List.prefix_append _ _, ↓reduceIte]
  unfold rvFindL
  rw [show (List.range (preMsgL x o).length).find? (fun i => decide (rvPatL <+: (preMsgL x o).drop i))
      = some (preRVHeadL.length + x.PreRV'.length + 2) from ?_]
  · dsimp only
    rw [← List.drop_drop, hk, List.drop_left, parseRVD_rvStr]; rfl
  rw [List.find?_range_eq_some]
  refine ⟨by rw [hk]; simp, ?_, ?_⟩
  · rw [List.mem_range, hmsg]; simp only [List.length_append, hC, rvPatL_length]; omega
  intro j hj
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hp
  rw [hmsg] at hp
  by_cases hjP : j < preRVHeadL.length
  · rw [List.drop_append_of_le_length (Nat.le_of_lt hjP)] at hp
    obtain ⟨q, hq, hne⟩ := preRVHead_noPat j hjP
    exact hne (zip_eq_of_prefix_append _ _ _ hp q hq)
  obtain ⟨m, rfl⟩ : ∃ m, j = preRVHeadL.length + m := ⟨j - preRVHeadL.length, by omega⟩
  rw [← List.drop_drop, List.drop_left] at hp
  by_cases hm : m ≤ x.PreRV'.length
  · rw [List.drop_append_of_le_length hm] at hp
    exact not_rvPat_prefix_comma _ _ (by simp; omega) hp
  · obtain rfl : m = x.PreRV'.length + 1 := by omega
    rw [← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by rw [hC]; omega)] at hp
    obtain ⟨q, hq, hne⟩ := sep_noPat
    exact hne (zip_eq_of_prefix_append _ _ _ hp q hq)

/-- **On a failed UID precondition's message, `rvOfMsg` is `0`** (K10-23, option (b)): the message does not
start with `preRVHeadL` (the two prefixes differ at byte 21), whatever the stored UID holds. -/
theorem rvOfMsgL_preMsgL_uid (x : Input) (o : Obj)
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = true) : rvOfMsgL (preMsgL x o) = 0 := by
  have hmsg : preMsgL x o = go!"Precondition failed: UID in precondition: " ++
      (x.PreUID' ++ (go!", UID in object meta: " ++ o.UID')) := by
    simp only [preMsgL, hb, ↓reduceIte, List.append_assoc]
  have hn : ¬ preRVHeadL <+: preMsgL x o := by
    rw [hmsg]
    intro h
    obtain ⟨q, hq, hne⟩ : ∃ q ∈ (go!"Precondition failed: UID in precondition: " : GoString).zip preRVHeadL,
        q.1 ≠ q.2 := by decide
    exact hne (zip_eq_of_prefix_append _ _ _ h q hq)
  simp only [rvOfMsgL, hn, ↓reduceIte]

/-- A failed resource-version precondition's message, as a concatenation. -/
theorem preMsgL_rv_app (x : Input) (o : Obj)
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false) :
    preMsgL x o = preRVHeadL ++ (x.PreRV' ++ (go!", " ++ (rvPatL ++ rvStr o.ResourceVersion'))) := by
  simp only [preMsgL, hb, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  rfl

/-- A failed UID precondition's message does not start with `preRVHeadL` (the prefixes differ at
byte 21). -/
theorem not_preRVHead_uid (x : Input) (o : Obj)
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = true) : ¬ preRVHeadL <+: preMsgL x o := by
  have hmsg : preMsgL x o = go!"Precondition failed: UID in precondition: " ++
      (x.PreUID' ++ (go!", UID in object meta: " ++ o.UID')) := by
    simp only [preMsgL, hb, ↓reduceIte, List.append_assoc]
  rw [hmsg]
  intro h
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ (go!"Precondition failed: UID in precondition: " : GoString).zip preRVHeadL,
      q.1 ≠ q.2 := by decide
  exact hne (zip_eq_of_prefix_append _ _ _ h q hq)

/-- The pattern does not start in a resource-version message before the object's revision's own
occurrence, at a position from which the rest of the precondition string is shorter than it. -/
theorem rvPat_not_at (P R : GoString) (j : Nat) (hj : j < preRVHeadL.length + P.length + 2)
    (hs : j < preRVHeadL.length ∨ P.length < j + rvPatL.length - preRVHeadL.length) :
    ¬ rvPatL <+: (preRVHeadL ++ (P ++ (go!", " ++ R))).drop j := by
  have hC : (go!", ").length = 2 := rfl
  intro hp
  by_cases hjP : j < preRVHeadL.length
  · rw [List.drop_append_of_le_length (Nat.le_of_lt hjP)] at hp
    obtain ⟨q, hq, hne⟩ := preRVHead_noPat j hjP
    exact hne (zip_eq_of_prefix_append _ _ _ hp q hq)
  obtain ⟨m, rfl⟩ : ∃ m, j = preRVHeadL.length + m := ⟨j - preRVHeadL.length, by omega⟩
  rw [← List.drop_drop, List.drop_left] at hp
  by_cases hm : m ≤ P.length
  · rw [List.drop_append_of_le_length hm] at hp
    exact not_rvPat_prefix_comma _ _ (by simp; omega) hp
  · obtain rfl : m = P.length + 1 := by omega
    rw [← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by rw [hC]; omega)] at hp
    obtain ⟨q, hq, hne⟩ := sep_noPat
    exact hne (zip_eq_of_prefix_append _ _ _ hp q hq)

/-- **On a failed resource-version precondition's message, `rvOfMsg` is `0` or the object's
revision**, whatever the precondition string (K10-25): the pattern's first occurrence is the object's
own (its revision read back), or more than eight bytes before it (the rest does not parse: `0`); in
between it cannot start (`rvPat_not_at`). -/
theorem rvOfMsgL_preMsgL_rv (x : Input) (o : Obj)
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false) :
    rvOfMsgL (preMsgL x o) = 0 ∨ rvOfMsgL (preMsgL x o) = o.ResourceVersion' := by
  have hmsg := preMsgL_rv_app x o hb
  have hH : preRVHeadL.length = 54 := rfl
  have hC : (go!", ").length = 2 := rfl
  have hrs : (rvStr o.ResourceVersion').length ≤ 8 := by unfold rvStr; split <;> simp [rvBytes]
  have hk : (preMsgL x o).drop (preRVHeadL.length + x.PreRV'.length + 2) =
      rvPatL ++ rvStr o.ResourceVersion' := by
    rw [hmsg, ← List.append_assoc, ← List.append_assoc]
    exact List.drop_left' (by simp only [List.length_append, hC])
  have hlen : (preMsgL x o).length =
      preRVHeadL.length + x.PreRV'.length + 2 + rvPatL.length + (rvStr o.ResourceVersion').length := by
    rw [hmsg]; simp only [List.length_append, hC]; omega
  unfold rvOfMsgL
  simp only [show preRVHeadL <+: preMsgL x o by rw [hmsg]; exact List.prefix_append _ _, ↓reduceIte]
  unfold rvFindL
  cases hf : (List.range (preMsgL x o).length).find? (fun i => decide (rvPatL <+: (preMsgL x o).drop i)) with
  | none => exact Or.inl rfl
  | some i =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨hpi, hil, hmin⟩ := hf
    have hle : i ≤ preRVHeadL.length + x.PreRV'.length + 2 := by
      refine Nat.not_lt.mp fun h => ?_
      have := hmin _ h
      rw [hk] at this
      simp at this
    rcases Nat.lt_or_ge i (preRVHeadL.length + x.PreRV'.length + 2) with hlt | hge
    · by_cases h8 : i + 8 < preRVHeadL.length + x.PreRV'.length + 2
      · left
        dsimp only
        have : parseRVD ((preMsgL x o).drop (i + rvPatL.length)) = none := by
          simp only [parseRVD, List.length_drop, hlen]
          split
          · omega
          · split
            · omega
            · rfl
        rw [this]; rfl
      · exfalso
        simp only [decide_eq_true_eq] at hpi
        rw [hmsg] at hpi
        exact rvPat_not_at _ _ i (by omega) (by rw [rvPatL_length]; omega) hpi
    · obtain rfl : i = preRVHeadL.length + x.PreRV'.length + 2 := by omega
      right
      dsimp only
      rw [← List.drop_drop, hk, List.drop_left, parseRVD_rvStr]; rfl

/-- **`rvOfMsg` of any precondition message is `0` or the object's revision** (K10-23; K10-25: for
any precondition string): the UID branch gives `0`, the resource-version branch `rvOfMsgL_preMsgL_rv`. -/
theorem rvOfMsgL_preMsgL_cases (x : Input) (o : Obj) :
    rvOfMsgL (preMsgL x o) = 0 ∨ rvOfMsgL (preMsgL x o) = o.ResourceVersion' := by
  cases hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID'))
  · exact rvOfMsgL_preMsgL_rv x o hb
  · exact Or.inl (rvOfMsgL_preMsgL_uid x o hb)

/-- **Equal precondition messages on the resource-version branch name the same revision** (K10-25):
the other object's message is on the same branch (`not_preRVHead_uid`) and the revisions' strings
agree after the common prefix (`rvStr_inj`). -/
theorem preMsgL_rv_eq (x : Input) (o o' : Obj) (h : preMsgL x o = preMsgL x o')
    (hb : (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false) :
    (x.HasPreUID' && !decide (x.PreUID' = o'.UID')) = false ∧
      o'.ResourceVersion' = o.ResourceVersion' := by
  have hb' : (x.HasPreUID' && !decide (x.PreUID' = o'.UID')) = false := by
    cases hc : (x.HasPreUID' && !decide (x.PreUID' = o'.UID'))
    · rfl
    · exfalso
      apply not_preRVHead_uid x o' hc
      rw [← h, preMsgL_rv_app x o hb]; exact List.prefix_append _ _
  refine ⟨hb', ?_⟩
  have he := h
  rw [preMsgL_rv_app x o hb, preMsgL_rv_app x o' hb'] at he
  simp only [List.append_cancel_left_eq] at he
  exact rvStr_inj he.symm

/-- **A list's items that decode give their resource versions back.** -/
theorem decItemRVsL_encItemsL (os : List Obj) (hl : (encItemsL os).length < 2 ^ 64)
    (hs : (decItemRVsL (encItemsL os)).isSome) :
    ∃ ds, decItemRVsL (encItemsL os) = some ds ∧
      ds.map (·.ResourceVersion') = os.map (·.ResourceVersion') := by
  induction os with
  | nil => exact ⟨[], by simp [encItemsL, decItemRVsL], rfl⟩
  | cons o os ih =>
    have he : encItemsL (o :: os) = encItemL o ++ encItemsL os := by
      simp [encItemsL_eq]
    rw [he] at hl hs ⊢
    have hl' : (encItemsL os).length < 2 ^ 64 := by simp at hl; omega
    obtain ⟨e, he'⟩ : ∃ e, e = encodeWith tagV1 o := ⟨_, rfl⟩
    have hel : e.length < 2 ^ 64 := by simp [encItemL, ← he', rvBytes_length] at hl; omega
    have hn : (bytesBE (rvBytes (W64 (e.length : Int)))).toNat = e.length := by
      rw [bytesBE_rvBytes]; simp only [W64, BitVec.toNat_ofInt]; omega
    have hne : encItemL o ++ encItemsL os ≠ [] := by simp [encItemL, rvBytes]
    have hdrop : (encItemL o ++ encItemsL os).drop 16 = e ++ encItemsL os := by
      simp [encItemL, ← he', rvBytes]
    have h8 : ((encItemL o ++ encItemsL os).drop 8).take 8 = rvBytes (W64 (e.length : Int)) := by
      simp [encItemL, ← he', rvBytes]
    have h0 : (encItemL o ++ encItemsL os).take 8 = rvBytes o.ResourceVersion' := by
      simp [encItemL, ← he', rvBytes]
    have hlen16 : ¬ (encItemL o ++ encItemsL os).length < 16 := by
      simp [encItemL, rvBytes]
    have hunf : decItemRVsL (encItemL o ++ encItemsL os) =
        match decodeD e with
        | none => none
        | some d => (decItemRVsL (encItemsL os)).map fun rest =>
            { d with ResourceVersion' := o.ResourceVersion' } :: rest := by
      rw [decItemRVsL]
      simp only [hne, hlen16, dite_false, ite_false]
      simp only [hdrop, h8, h0, hn]
      simp only [bytesBE_rvBytes, List.length_append, List.take_left', List.drop_left']
      simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false]
      rfl
    rw [hunf] at hs ⊢
    split at hs
    · simp at hs
    · rename_i d hd
      simp only [Option.isSome_map] at hs
      obtain ⟨ds, hds, hmap⟩ := ih hl' hs
      refine ⟨{ d with ResourceVersion' := o.ResourceVersion' } :: ds, by simp [hds], ?_⟩
      simp [hmap]

/-- **(K8-42) A list's items whose fields fit decode** (`decItemRVsL_encItemsL`'s premise). -/
theorem decItemRVsL_encItemsL_isSome (os : List Obj) (hl : (encItemsL os).length < 2 ^ 64)
    (hf : ∀ o ∈ os, fitsD o) : (decItemRVsL (encItemsL os)).isSome := by
  induction os with
  | nil => simp [encItemsL, decItemRVsL]
  | cons o os ih =>
    have he : encItemsL (o :: os) = encItemL o ++ encItemsL os := by
      simp [encItemsL_eq]
    rw [he] at hl ⊢
    have hl' : (encItemsL os).length < 2 ^ 64 := by simp at hl; omega
    obtain ⟨e, he'⟩ : ∃ e, e = encodeWith tagV1 o := ⟨_, rfl⟩
    have hel : e.length < 2 ^ 64 := by simp [encItemL, ← he', rvBytes_length] at hl; omega
    have hn : (bytesBE (rvBytes (W64 (e.length : Int)))).toNat = e.length := by
      rw [bytesBE_rvBytes]; simp only [W64, BitVec.toNat_ofInt]; omega
    have hne : encItemL o ++ encItemsL os ≠ [] := by simp [encItemL, rvBytes]
    have hdrop : (encItemL o ++ encItemsL os).drop 16 = e ++ encItemsL os := by
      simp [encItemL, ← he', rvBytes]
    have h8 : ((encItemL o ++ encItemsL os).drop 8).take 8 = rvBytes (W64 (e.length : Int)) := by
      simp [encItemL, ← he', rvBytes]
    have h0 : (encItemL o ++ encItemsL os).take 8 = rvBytes o.ResourceVersion' := by
      simp [encItemL, ← he', rvBytes]
    have hlen16 : ¬ (encItemL o ++ encItemsL os).length < 16 := by
      simp [encItemL, rvBytes]
    have hunf : decItemRVsL (encItemL o ++ encItemsL os) =
        match decodeD e with
        | none => none
        | some d => (decItemRVsL (encItemsL os)).map fun rest =>
            { d with ResourceVersion' := o.ResourceVersion' } :: rest := by
      rw [decItemRVsL]
      simp only [hne, hlen16, dite_false, ite_false]
      simp only [hdrop, h8, h0, hn]
      simp only [bytesBE_rvBytes, List.length_append, List.take_left', List.drop_left']
      simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false]
      rfl
    rw [hunf, he', decodeD_encode tagV1 (Or.inl rfl) o (hf o List.mem_cons_self)]
    simp only [Option.isSome_map]
    exact ih hl' (fun o' ho' => hf o' (List.mem_cons_of_mem _ ho'))

/-- **What `HistoryRevs` needs of one operation** (see the file header): the precondition's string is
shorter than `rvOfMsg`'s pattern, and a successful list's items decode, their encoding shorter than
`2^64`. -/
def HistOpOk (x : Input) (y : Output) : Prop :=
  x.PreRV'.length < rvPatL.length ∧
  (x.Kind' = W64 4 → y.Err' = W64 0 → (decItemRVsL y.Items').isSome ∧ y.Items'.length < 2 ^ 64)

/-- **How many revisions `HistoryRevs` may record for one operation**: at most seven (`MinRV`,
`PreRV`, the cached object's, `ErrRV`, `ListRV`, `RV`, the error message's) plus one per decoded
watch event of an unfailed watch and one per decoded item of a successful list: only those
`HistoryRevs` decodes (an error's `Items'` is bound by nothing; K8-40, coordinator decision (4)). -/
def opCost (x : Input) (y : Output) : Nat :=
  7 + (if x.Kind' = W64 5 ∧ y.WFailed' = false then ((decWEventsL y.WEvents').getD []).length else 0) +
    (if x.Kind' = W64 4 ∧ y.Err' = W64 0 then ((decItemRVsL y.Items').getD []).length else 0)

/-- `opCost` summed over a history: a bound on the sizes of the maps `HistoryRevs` builds. -/
def histCost (xs : List (Input × Output)) : Nat := (xs.map fun p => opCost p.1 p.2).sum

/-- **Every revision `HistoryRevs` records for one operation is below `B`** (export.go:219-264, the
conditions under which it records each): the `MinRV` (G15), a precondition's `PreRV`, a used cached
object's, a watch's decoded events but errors (`e.t ≠ 4`: bookmarks and types below `WError`), and, not
for a watch, `ErrRV`, `ListRV`, the error message's (`rvOfMsg`), a success's `RV` and a successful list's
decoded items. `RunStore` gives it from `inOkD`'s `InRevsBelow`, `Gen`'s cached-object bound and
`storeDoOk`'s `OutRevsBelow` (ledger 2026-11-28, "`HistoryRevs` / `CheckShared`: `RevsLBelow`"). -/
def RecBelow (B : Nat) (x : Input) (y : Output) : Prop :=
  ((x.Kind' = W64 5 ∨ y.Err' ≠ W64 6) → ∀ r, parseRVD x.MinRV' = some r → uint.nat r < B) ∧
  (∀ r, x.HasPreRV' = true → parseRVD x.PreRV' = some r → uint.nat r < B) ∧
  (x.UseCached' = true → uint.nat x.Cached'.ResourceVersion' < B) ∧
  (x.Kind' = W64 5 → y.WFailed' = false → ∀ evs, decWEventsL y.WEvents' = some evs → ∀ e ∈ evs,
    e.t ≠ 4 → uint.nat e.o.ResourceVersion' < B) ∧
  (x.Kind' ≠ W64 5 → uint.nat y.ErrRV' < B ∧ uint.nat y.ListRV' < B ∧
    uint.nat (rvOfMsgL y.ErrMsg') < B ∧ (y.Err' = W64 0 → uint.nat y.RV' < B) ∧
    (x.Kind' = W64 4 → y.Err' = W64 0 → ∀ os, decItemRVsL y.Items' = some os → ∀ o ∈ os,
      uint.nat o.ResourceVersion' < B))

end pure

end k8s_etcd3
end EtcdGrove
end Perennial
