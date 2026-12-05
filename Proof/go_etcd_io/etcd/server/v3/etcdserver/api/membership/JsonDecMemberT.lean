/-
**What the encoding/json model decodes into a `membership.Member`, on any bytes** (json-member2,
2026-12-04): `membership.memRunT`, a transcription of jsongen's generated decoder (`jdec_Member`,
`jdecMember_Member`, `jdec_S_string`, membership's `json_model_gen.go`) step by step over the pure forms
of `models.lab/jsoncodec`'s helpers (their specs, `Net/Spec/models_lab/jsoncodec/`), positions as `Nat`.

A step is `none` (**stuck**) where the generated code is stuck (`jdec_S_string` decoding a non-empty
array into a slice already set by an earlier member: a repeated URL key, exact or case-folded; the model
calls `jsoncodec.Stuck()` there, `notes/json-model.md`), where a helper's spec does not cover its inputs
(an index out of range, a scan not Done where the helper needs a complete value), or out of fuel (each
loop gets `bs.length + 1` rounds); valid input never reaches the last two, which only shrink what the
specs over it claim. Elsewhere it is the decoder: a member's state `MemSt` (the decoded fields, whether
each URL list is still the nil slice it started as, whether an error was recorded: a value of the wrong
kind or out of range, which real encoding/json reports after decoding the rest).

`memNoStuck m0 bs` (valid bytes do not get stuck) is the total spec's premise; `memDecodeT` the decoded
state when the bytes are valid and no error was recorded. Pure, but `membership.errOwn`/`memOwnT`/
`memDecPostT`, the heap side.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMember
public import Net.Spec.models_lab.jsoncodec.Uint
public import Net.Spec.models_lab.jsoncodec.Member
public import Perennial.Spec.strings.EqualFold

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-! ## The helpers' pure forms (each `none` outside its spec's premises) -/

/-- `At(b, i)`: the first index after the whitespace at `i`, and its byte. -/
def membership.jAt (bs : List w8) (i : Nat) : Option (Nat × w8) :=
  if i ≤ bs.length then (bs[JsonScan.skipEnd bs i]?).map fun c => (JsonScan.skipEnd bs i, c)
  else none

/-- `ValueEnd(b, j)`: the index after the complete value at `j`. -/
def membership.jEnd (bs : List w8) (j : Nat) : Option Nat :=
  if j ≤ bs.length ∧ (JsonScan.scanL (bs.drop j) true).1 = 0 then
    some (j + (JsonScan.scanL (bs.drop j) true).2)
  else none

/-- `Empty(b, j)` at an opening bracket: whether the container closes right away, the index after. -/
def membership.jEmpty (bs : List w8) (j : Nat) : Option (Bool × Nat) :=
  if j < bs.length then
    (bs[JsonScan.skipEnd bs (j + 1)]?).map fun c =>
      if c = W8 93 ∨ c = W8 125 then (true, JsonScan.skipEnd bs (j + 1) + 1) else (false, j + 1)
  else none

/-- `Next(b, k)`: whether a `,` follows, and the index after that byte. -/
def membership.jNext (bs : List w8) (k : Nat) : Option (Bool × Nat) :=
  (membership.jAt bs k).map fun jc => (decide (jc.2 = W8 44), jc.1 + 1)

/-- `Member(b, k)`: the key's contents and the index after the byte after it (the colon). -/
def membership.jMem (bs : List w8) (k : Nat) : Option (List w8 × Nat) :=
  if k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some (W8 34) ∧
      models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs k + 1) < bs.length then
    some (models_lab.jsoncodec.unqFrom bs (JsonScan.skipEnd bs k + 1),
      JsonScan.skipEnd bs (models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs k + 1) + 1) + 1)
  else none

/-- `String(b, i)`: contents, status (`Set` 0, `Keep` 1, `TypeErr` 2) and the index after. -/
def membership.jStr (bs : List w8) (i : Nat) : Option (List w8 × w64 × Nat) :=
  match membership.jAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 34 then
      some (models_lab.jsoncodec.unqFrom bs (j + 1), W64 0, models_lab.jsoncodec.unqEnd bs (j + 1) + 1)
    else (membership.jEnd bs j).map fun k => ([], if c = W8 110 then W64 1 else W64 2, k)

/-- `Bool(b, i)`: value, status and the index after. -/
def membership.jBool (bs : List w8) (i : Nat) : Option (Bool × w64 × Nat) :=
  match membership.jAt bs i with
  | none => none
  | some (j, c) =>
    (membership.jEnd bs j).map fun k => (decide (c = W8 116),
      if c = W8 116 ∨ c = W8 102 then W64 0 else if c = W8 110 then W64 1 else W64 2, k)

/-- The largest `uint64`, `Uint`'s `max` for a `types.ID`. -/
abbrev membership.maxU64 : Nat := 18446744073709551615

/-- `Uint(b, i, maxUint64)`: value, status and the index after. -/
def membership.jUint (bs : List w8) (i : Nat) : Option (w64 × w64 × Nat) :=
  match membership.jAt bs i with
  | none => none
  | some (j, c) =>
    (membership.jEnd bs j).map fun k =>
      (W64 ((models_lab.jsoncodec.uintRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2)
          membership.maxU64).1 : Int),
       W64 ((models_lab.jsoncodec.uintRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2)
          membership.maxU64).2 : Int), k)

/-! ## The decoder -/

/-- A `Member` being decoded: its fields, whether each URL list is still nil (as it started), and
whether an error was recorded. -/
structure membership.MemSt where
  m : apply.MemberM
  peerNil : Bool
  clientNil : Bool
  err : Bool

/-- What `jdec_S_string` does to a slice: keeps it (a value of another kind: an error), sets it nil
(`null`), or sets it to a fresh slice holding the strings (an array). -/
inductive membership.SRes where
  | keep
  | null
  | arr (xs : List (List w8))

/-- The slice's contents and nil-ness after `r`. -/
def membership.SRes.apply : membership.SRes → List (List w8) → Bool → List (List w8) × Bool
  | .keep, xs, n => (xs, n)
  | .null, _, _ => ([], true)
  | .arr ys, _, _ => (ys, false)

/-- `jdec_S_string`'s element loop from `k` (after `[`), `acc` decoded so far, `er` an error seen:
the elements, the error flag and the index after `]`. -/
def membership.strsLoop (bs : List w8) :
    Nat → Nat → List (List w8) → Bool → Option (List (List w8) × Bool × Nat)
  | 0, _, _, _ => none
  | f + 1, k, acc, er =>
    match membership.jStr bs k with
    | none => none
    | some (y, s, k1) =>
      match membership.jNext bs k1 with
      | none => none
      | some (more, k2) =>
        if more then
          membership.strsLoop bs f k2 (acc ++ [if s = W64 0 then y else []]) (er || decide (s = W64 2))
        else some (acc ++ [if s = W64 0 then y else []], er || decide (s = W64 2), k2)

/-- **`jdec_S_string(b, i, p, e)`** into a slice that is nil iff `isNil`: what it does to the slice,
whether it records an error, the index after the value; `none` where it is stuck (a non-empty array
into a non-nil slice). -/
def membership.decStrs (bs : List w8) (i : Nat) (isNil : Bool) :
    Option (membership.SRes × Bool × Nat) :=
  match membership.jAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 110 then some (.null, false, j + 4)
    else if c ≠ W8 91 then (membership.jEnd bs j).map fun k => (.keep, true, k)
    else
      match membership.jEmpty bs j with
      | none => none
      | some (true, k) => some (.arr [], false, k)
      | some (false, k) =>
        if isNil then
          (membership.strsLoop bs (bs.length + 1) k [] false).map fun r => (.arr r.1, r.2.1, r.2.2)
        else none

/-- A `Member`'s fields, as `jdecMember_Member` finds them. -/
inductive membership.MemField where
  | id
  | peer
  | learner
  | name
  | client

open Classical in
/-- **The field a member's key decodes into** (`jdecMember_Member`): the field of that exact JSON name,
else the first (in the same order) whose name equals it under case folding, else none (skipped). -/
def membership.memFieldOf (key : List w8) : Option membership.MemField :=
  if key = go!"id" then some .id
  else if key = go!"peerURLs" then some .peer
  else if key = go!"isLearner" then some .learner
  else if key = go!"name" then some .name
  else if key = go!"clientURLs" then some .client
  else if strings.equalFold key go!"id" then some .id
  else if strings.equalFold key go!"peerURLs" then some .peer
  else if strings.equalFold key go!"isLearner" then some .learner
  else if strings.equalFold key go!"name" then some .name
  else if strings.equalFold key go!"clientURLs" then some .client
  else none

/-- **The value at `i` decoded into field `f` of `st`**, and the index after it. -/
def membership.memField (bs : List w8) (i : Nat) (st : membership.MemSt) :
    membership.MemField → Option (membership.MemSt × Nat)
  | .id => (membership.jUint bs i).map fun r =>
      ({ st with m := if r.2.1 = W64 0 then { st.m with id := r.1 } else st.m,
                 err := st.err || decide (r.2.1 = W64 2) }, r.2.2)
  | .learner => (membership.jBool bs i).map fun r =>
      ({ st with m := if r.2.1 = W64 0 then { st.m with isLearner := r.1 } else st.m,
                 err := st.err || decide (r.2.1 = W64 2) }, r.2.2)
  | .name => (membership.jStr bs i).map fun r =>
      ({ st with m := if r.2.1 = W64 0 then { st.m with name := r.1 } else st.m,
                 err := st.err || decide (r.2.1 = W64 2) }, r.2.2)
  | .peer => (membership.decStrs bs i st.peerNil).map fun r =>
      ({ st with m := { st.m with peerURLs := (r.1.apply st.m.peerURLs st.peerNil).1 },
                 peerNil := (r.1.apply st.m.peerURLs st.peerNil).2, err := st.err || r.2.1 }, r.2.2)
  | .client => (membership.decStrs bs i st.clientNil).map fun r =>
      ({ st with m := { st.m with clientURLs := (r.1.apply st.m.clientURLs st.clientNil).1 },
                 clientNil := (r.1.apply st.m.clientURLs st.clientNil).2, err := st.err || r.2.1 }, r.2.2)

/-- **`jdecMember_Member(b, i, key, p, e)`**: the member's value decoded into its field, or skipped. -/
def membership.memMember (bs : List w8) (i : Nat) (key : List w8) (st : membership.MemSt) :
    Option (membership.MemSt × Nat) :=
  match membership.memFieldOf key with
  | some f => membership.memField bs i st f
  | none =>
    if i ≤ bs.length then (membership.jEnd bs (JsonScan.skipEnd bs i)).map fun k => (st, k)
    else none

/-- `jdec_Member`'s member loop from `k` (after `{`, or after a `,`). -/
def membership.memLoop (bs : List w8) :
    Nat → Nat → membership.MemSt → Option (membership.MemSt × Nat)
  | 0, _, _ => none
  | f + 1, k, st =>
    match membership.jMem bs k with
    | none => none
    | some (key, k1) =>
      match membership.memMember bs k1 key st with
      | none => none
      | some (st', k2) =>
        match membership.jNext bs k2 with
        | none => none
        | some (more, k3) => if more then membership.memLoop bs f k3 st' else some (st', k3)

/-- **`jdec_Member(b, i, p, e)`**: the state after decoding the value at `i`, and the index after. -/
def membership.decMember (bs : List w8) (i : Nat) (st : membership.MemSt) :
    Option (membership.MemSt × Nat) :=
  match membership.jAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 110 then some (st, j + 4)
    else if c ≠ W8 123 then (membership.jEnd bs j).map fun k => ({ st with err := true }, k)
    else
      match membership.jEmpty bs j with
      | none => none
      | some (true, k) => some (st, k)
      | some (false, k) => membership.memLoop bs (bs.length + 1) k st

/-- The start of a decoding: `m0`, both URL lists nil, no error. -/
def membership.memSt0 (m0 : apply.MemberM) : membership.MemSt := ⟨m0, true, true, false⟩

/-- `bs` is one JSON value with whitespace after it (`jsoncodec.validL`, what `Valid` decides). -/
def membership.memValid (bs : List w8) : Prop :=
  (JsonScan.scanF bs true).1 = W64 0 ∧ JsonScan.skipEnd bs (JsonScan.scanL bs true).2 = bs.length

/-- **The decoding of valid bytes `bs` into a `Member` holding `m0`** (its URL lists nil): the state
`jdec_Member` leaves; `none` where it is stuck. -/
def membership.memRunT (m0 : apply.MemberM) (bs : List w8) : Option membership.MemSt :=
  (membership.decMember bs 0 (membership.memSt0 m0)).map (·.1)

/-- **The total spec's premise**: valid bytes do not get the decoder stuck. -/
def membership.memNoStuck (m0 : apply.MemberM) (bs : List w8) : Prop :=
  membership.memValid bs → (membership.memRunT m0 bs).isSome

open Classical in
/-- **The decoded state, when `bs` decodes without error** (valid, not stuck, no error recorded). -/
def membership.memDecodeT (m0 : apply.MemberM) (bs : List w8) : Option membership.MemSt :=
  if membership.memValid bs then
    match membership.memRunT m0 bs with
    | some st => if st.err then none else some st
    | none => none
  else none

theorem membership.memDecodeT_some {m0 : apply.MemberM} {bs : List w8} {st : membership.MemSt}
    (h : membership.memDecodeT m0 bs = some st) :
    membership.memValid bs ∧ membership.memRunT m0 bs = some st ∧ st.err = false := by
  unfold membership.memDecodeT at h
  split at h
  · rename_i hv
    split at h
    · rename_i st' hr
      split at h
      · cases h
      · rename_i he; cases h; exact ⟨hv, hr, by simpa using he⟩
    · cases h
  · cases h

/-! ## Facts about the helpers' pure forms -/

theorem membership.jAt_some {bs : List w8} {i j : Nat} {c : w8}
    (h : membership.jAt bs i = some (j, c)) :
    i ≤ bs.length ∧ j = JsonScan.skipEnd bs i ∧ bs[JsonScan.skipEnd bs i]? = some c ∧
      j < bs.length := by
  unfold membership.jAt at h
  split at h
  · rename_i hi
    cases hc : bs[JsonScan.skipEnd bs i]? with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hi, rfl, rfl, ?_⟩
      exact (List.getElem?_eq_some_iff.mp hc).1
  · cases h

theorem membership.jEnd_some {bs : List w8} {j k : Nat} (h : membership.jEnd bs j = some k) :
    j ≤ bs.length ∧ (JsonScan.scanL (bs.drop j) true).1 = 0 ∧
      k = j + (JsonScan.scanL (bs.drop j) true).2 := by
  unfold membership.jEnd at h
  split at h
  · rename_i hh; cases h; exact ⟨hh.1, hh.2, rfl⟩
  · cases h

theorem membership.jEmpty_some {bs : List w8} {j k : Nat} {e : Bool}
    (h : membership.jEmpty bs j = some (e, k)) :
    j < bs.length ∧ ∃ c, bs[JsonScan.skipEnd bs (j + 1)]? = some c ∧
      (if c = W8 93 ∨ c = W8 125 then (true, JsonScan.skipEnd bs (j + 1) + 1) else (false, j + 1)) =
        (e, k) := by
  unfold membership.jEmpty at h
  split at h
  · rename_i hj
    cases hc : bs[JsonScan.skipEnd bs (j + 1)]? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨hj, c, rfl, h⟩
  · cases h

theorem membership.jNext_some {bs : List w8} {k k2 : Nat} {more : Bool}
    (h : membership.jNext bs k = some (more, k2)) :
    ∃ c, k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some c ∧ more = decide (c = W8 44) ∧
      k2 = JsonScan.skipEnd bs k + 1 ∧ JsonScan.skipEnd bs k < bs.length := by
  unfold membership.jNext at h
  cases ha : membership.jAt bs k with
  | none => rw [ha] at h; cases h
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hi, rfl, hc, hj⟩ := membership.jAt_some ha
    exact ⟨c, hi, hc, h.1.symm, h.2.symm, hj⟩

theorem membership.jMem_some {bs : List w8} {k k1 : Nat} {key : List w8}
    (h : membership.jMem bs k = some (key, k1)) :
    k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some (W8 34) ∧
      models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs k + 1) < bs.length ∧
      key = models_lab.jsoncodec.unqFrom bs (JsonScan.skipEnd bs k + 1) ∧
      k1 = JsonScan.skipEnd bs (models_lab.jsoncodec.unqEnd bs (JsonScan.skipEnd bs k + 1) + 1) + 1 := by
  unfold membership.jMem at h
  split at h
  · rename_i hh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hh.1, hh.2.1, hh.2.2, h.1.symm, h.2.symm⟩
  · cases h

theorem membership.memRunT_eq {m0 : apply.MemberM} {bs : List w8} {st : membership.MemSt}
    (h : membership.memRunT m0 bs = some st) :
    ∃ k, membership.decMember bs 0 (membership.memSt0 m0) = some (st, k) := by
  unfold membership.memRunT at h
  cases hd : membership.decMember bs 0 (membership.memSt0 m0) with
  | none => rw [hd] at h; cases h
  | some r =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨r.2, by rw [← h]⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

include sem in
/-- **The decoder's error slot `*e`**: nil exactly while no error was recorded (`set = false`). -/
def membership.errOwn (e : Loc) (set : Bool) : IProp GF :=
  iprop(∃ ev : GoInterface, e ↦ ev ∗ ⌜ev = interface.nil ↔ set = false⌝)

include sem package_sem in
open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **A `*Member` `p` in decoding state `st`**, field by field (as `memOwn`): each URL list owned,
and nil while `st` says so; the peer URLs non-nil otherwise (recover-proof item 2, 2026-12-04). -/
def membership.memOwnT (p : Loc) (st : membership.MemSt) : IProp GF :=
  iprop(∃ (sp sc : GoSlice),
    structFieldRef membership.Member go!"ID" p ↦ (st.m.id : go_etcd_io.etcd.client.pkg.v3.types.ID) ∗
    structFieldRef membership.RaftAttributes go!"PeerURLs"
      (structFieldRef membership.Member go!"RaftAttributes" p) ↦ sp ∗
    structFieldRef membership.RaftAttributes go!"IsLearner"
      (structFieldRef membership.Member go!"RaftAttributes" p) ↦ st.m.isLearner ∗
    structFieldRef membership.Attributes go!"Name"
      (structFieldRef membership.Member go!"Attributes" p) ↦ st.m.name ∗
    structFieldRef membership.Attributes go!"ClientURLs"
      (structFieldRef membership.Member go!"Attributes" p) ↦ sc ∗
    sp ↦* st.m.peerURLs ∗ sc ↦* st.m.clientURLs ∗
    ⌜(st.peerNil = true ↔ sp = slice.nil) ∧ (st.clientNil = true → sc = slice.nil)⌝)

include sem package_sem in
open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **What decoding into `*p` leaves in state `st`**: the struct with `st`'s fields and URL lists, each
URL list nil if `st` says so (B3 option (b): `null` or no key leaves it nil), and (recover-proof item 2,
2026-12-04, ledger; pending coordinator-E) the peer URLs non-nil otherwise (an array, `[]` included, decodes to a
fresh non-nil slice, as Go's `encoding/json`). -/
def membership.memDecPostT (p : Loc) (st : membership.MemSt) : IProp GF :=
  iprop(∃ v' : membership.Member, p ↦ v' ∗ v'.RaftAttributes'.PeerURLs' ↦* st.m.peerURLs ∗
    v'.Attributes'.ClientURLs' ↦* st.m.clientURLs ∗
    ⌜v'.ID' = st.m.id ∧ v'.RaftAttributes'.IsLearner' = st.m.isLearner ∧ v'.Attributes'.Name' = st.m.name ∧
      (st.peerNil = true → v'.RaftAttributes'.PeerURLs' = slice.nil) ∧
      (st.clientNil = true → v'.Attributes'.ClientURLs' = slice.nil) ∧
      (st.peerNil = false → v'.RaftAttributes'.PeerURLs' ≠ slice.nil)⌝)

end defs

end EtcdGrove
end Perennial
