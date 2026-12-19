/-
**What the encoding/json model decodes into an `etcdserverpb.HashKVResponse`** (#99, helper "http",
2026-12-19): a transcription of jsongen's generated decoders (`jdec_HashKVResponse`,
`jdecMember_HashKVResponse`, `jdec_P_ResponseHeader`, `jdec_ResponseHeader`, `jdecMember_ResponseHeader`,
etcdserverpb's `json_model_gen.go`) step by step over the pure forms of `models.lab/jsoncodec`'s helpers
(`DecPure.lean`), as `JsonDecHashKV.lean` does for the request. The object walk of a generated `jdec_T`
is the same for every struct `T` (`At`, `null`, a value of another kind an error, `Empty`, the member
loop), so it is written once, `objDec`, over the struct's member step. A step is `none` outside a
helper's spec (the decoding is not shown total: `HashByRev` decodes only bytes it knows,
`HashKVRespJsonRT.lean`).

The states: a `ResponseHeader` being decoded is its value and the error flag (`RhSt`); a
`HashKVResponse` is what is behind its `Header` pointer (`none`: the pointer is nil), its other decoded
fields and the error flag (`HrSt`); `hdrOwn` is the heap side of the `Header` pointer. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Net.Spec.models_lab.jsoncodec.Uint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI models_lab.jsoncodec go_etcd_io.etcd.api.v3

/-- The largest `uint64`, `Uint`'s `max` for a `uint64` field. -/
abbrev etcdserverpb.maxU64 : Nat := 18446744073709551615

/-- The largest `uint32`, `Uint`'s `max` for a `uint32` field. -/
abbrev etcdserverpb.maxU32 : Nat := 4294967295

/-- `Uint(b, i, mx)`: value, status (`Set` 0, `Keep` 1, `TypeErr` 2) and the index after. -/
def etcdserverpb.jUint (bs : List w8) (i : Nat) (mx : Nat) : Option (w64 × w64 × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    (dEnd bs j).map fun k =>
      (W64 ((uintRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2) mx).1 : Int),
       W64 ((uintRes c ((bs.drop j).take (JsonScan.scanL (bs.drop j) true).2) mx).2 : Int), k)

/-! ## The object walk of a generated `jdec_T` -/

/-- The member loop from `k` (after `{`, or after a `,`), with the struct's member step `mem`. -/
def etcdserverpb.objLoop {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat))
    (bs : List w8) : Nat → Nat → S → Option (S × Nat)
  | 0, _, _ => none
  | f + 1, k, st =>
    match dMem bs k with
    | none => none
    | some (key, k1) =>
      match mem bs k1 key st with
      | none => none
      | some (st', k2) =>
        match dNext bs k2 with
        | none => none
        | some (more, k3) => if more then etcdserverpb.objLoop mem bs f k3 st' else some (st', k3)

/-- **`jdec_T(b, i, p, e)`** for a struct `T` of member step `mem`: `null` leaves `*p`, a value of
another kind records an error (`setErr`), an object decodes its members in order. -/
def etcdserverpb.objDec {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat))
    (setErr : S → S) (bs : List w8) (i : Nat) (st : S) : Option (S × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 110 then some (st, j + 4)
    else if c ≠ W8 123 then (dEnd bs j).map fun k => (setErr st, k)
    else
      match dEmpty bs j with
      | none => none
      | some (true, k) => some (st, k)
      | some (false, k) => etcdserverpb.objLoop mem bs (bs.length + 1) k st

/-- A member that is no field: its value skipped. -/
def etcdserverpb.skipMem {S : Type} (bs : List w8) (i : Nat) (st : S) : Option (S × Nat) :=
  if i ≤ bs.length then (dEnd bs (JsonScan.skipEnd bs i)).map fun k => (st, k) else none

section pure
variable [GooseExts]

/-! ## `ResponseHeader` -/

/-- A `ResponseHeader` being decoded: its value, and whether an error was recorded. -/
structure etcdserverpb.RhSt where
  h : etcdserverpb.ResponseHeader
  err : Bool

/-- A `uint64` field of the header (`Uint`, bound `maxUint64`), stored by `set` on `Set`. -/
def etcdserverpb.rhU (bs : List w8) (i : Nat)
    (set : etcdserverpb.ResponseHeader → w64 → etcdserverpb.ResponseHeader) (st : etcdserverpb.RhSt) :
    Option (etcdserverpb.RhSt × Nat) :=
  (etcdserverpb.jUint bs i etcdserverpb.maxU64).map fun r =>
    (⟨if r.2.1 = W64 0 then set st.h r.1 else st.h, st.err || decide (r.2.1 = W64 2)⟩, r.2.2)

/-- An `int64` field of the header (`Int`, bound `maxInt64`), stored by `set` on `Set`. -/
def etcdserverpb.rhI (bs : List w8) (i : Nat)
    (set : etcdserverpb.ResponseHeader → w64 → etcdserverpb.ResponseHeader) (st : etcdserverpb.RhSt) :
    Option (etcdserverpb.RhSt × Nat) :=
  (etcdserverpb.jInt bs i).map fun r =>
    (⟨if r.2.1 = W64 0 then set st.h r.1 else st.h, st.err || decide (r.2.1 = W64 2)⟩, r.2.2)

open Classical in
/-- **`jdecMember_ResponseHeader(b, i, key, p, e)`**: the exact JSON names in field order, then the
same names under case folding, else the value skipped. -/
def etcdserverpb.rhMember (bs : List w8) (i : Nat) (key : List w8) (st : etcdserverpb.RhSt) :
    Option (etcdserverpb.RhSt × Nat) :=
  if key = go!"cluster_id" then etcdserverpb.rhU bs i (fun h y => { h with ClusterId' := y }) st
  else if key = go!"member_id" then etcdserverpb.rhU bs i (fun h y => { h with MemberId' := y }) st
  else if key = go!"revision" then etcdserverpb.rhI bs i (fun h y => { h with Revision' := y }) st
  else if key = go!"raft_term" then etcdserverpb.rhU bs i (fun h y => { h with RaftTerm' := y }) st
  else if key = go!"leader_id" then etcdserverpb.rhU bs i (fun h y => { h with LeaderId' := y }) st
  else if strings.equalFold key go!"cluster_id" then
    etcdserverpb.rhU bs i (fun h y => { h with ClusterId' := y }) st
  else if strings.equalFold key go!"member_id" then
    etcdserverpb.rhU bs i (fun h y => { h with MemberId' := y }) st
  else if strings.equalFold key go!"revision" then
    etcdserverpb.rhI bs i (fun h y => { h with Revision' := y }) st
  else if strings.equalFold key go!"raft_term" then
    etcdserverpb.rhU bs i (fun h y => { h with RaftTerm' := y }) st
  else if strings.equalFold key go!"leader_id" then
    etcdserverpb.rhU bs i (fun h y => { h with LeaderId' := y }) st
  else etcdserverpb.skipMem bs i st

/-- **`jdec_ResponseHeader(b, i, p, e)`**. -/
def etcdserverpb.rhDec (bs : List w8) (i : Nat) (st : etcdserverpb.RhSt) :
    Option (etcdserverpb.RhSt × Nat) :=
  etcdserverpb.objDec etcdserverpb.rhMember (fun st => ⟨st.h, true⟩) bs i st

/-- **`jdec_P_ResponseHeader(b, i, p, e)`** on a `*ResponseHeader` holding `hdr` (`none`: nil): `null`
sets it nil; else the header (a fresh zero one if nil) is decoded. -/
def etcdserverpb.rhPDec (bs : List w8) (i : Nat) (hdr : Option etcdserverpb.ResponseHeader)
    (err : Bool) : Option ((Option etcdserverpb.ResponseHeader × Bool) × Nat) :=
  match dAt bs i with
  | none => none
  | some (j, c) =>
    if c = W8 110 then some ((none, err), j + 4)
    else (etcdserverpb.rhDec bs i ⟨hdr.getD (zero_val etcdserverpb.ResponseHeader), err⟩).map
      fun r => ((some r.1.h, r.1.err), r.2)

/-! ## `HashKVResponse` -/

/-- A `HashKVResponse` being decoded: the header behind its `Header` pointer (`none`: nil), its
`Hash`, `CompactRevision` and `HashRevision`, and whether an error was recorded. -/
structure etcdserverpb.HrSt where
  hdr : Option etcdserverpb.ResponseHeader
  hash : w32
  crev : w64
  hrev : w64
  err : Bool

/-- The `Header` member. -/
def etcdserverpb.hrHdr (bs : List w8) (i : Nat) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  (etcdserverpb.rhPDec bs i st.hdr st.err).map fun r => ({ st with hdr := r.1.1, err := r.1.2 }, r.2)

/-- The `Hash` member (`Uint`, bound `maxUint32`, stored as a `uint32`). -/
def etcdserverpb.hrHash (bs : List w8) (i : Nat) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  (etcdserverpb.jUint bs i etcdserverpb.maxU32).map fun r =>
    ({ st with hash := if r.2.1 = W64 0 then W32 (uint.Z r.1) else st.hash,
               err := st.err || decide (r.2.1 = W64 2) }, r.2.2)

/-- The `CompactRevision` member. -/
def etcdserverpb.hrCrev (bs : List w8) (i : Nat) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  (etcdserverpb.jInt bs i).map fun r =>
    ({ st with crev := if r.2.1 = W64 0 then r.1 else st.crev,
               err := st.err || decide (r.2.1 = W64 2) }, r.2.2)

/-- The `HashRevision` member. -/
def etcdserverpb.hrHrev (bs : List w8) (i : Nat) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  (etcdserverpb.jInt bs i).map fun r =>
    ({ st with hrev := if r.2.1 = W64 0 then r.1 else st.hrev,
               err := st.err || decide (r.2.1 = W64 2) }, r.2.2)

open Classical in
/-- **`jdecMember_HashKVResponse(b, i, key, p, e)`**. -/
def etcdserverpb.hrMember (bs : List w8) (i : Nat) (key : List w8) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  if key = go!"header" then etcdserverpb.hrHdr bs i st
  else if key = go!"hash" then etcdserverpb.hrHash bs i st
  else if key = go!"compact_revision" then etcdserverpb.hrCrev bs i st
  else if key = go!"hash_revision" then etcdserverpb.hrHrev bs i st
  else if strings.equalFold key go!"header" then etcdserverpb.hrHdr bs i st
  else if strings.equalFold key go!"hash" then etcdserverpb.hrHash bs i st
  else if strings.equalFold key go!"compact_revision" then etcdserverpb.hrCrev bs i st
  else if strings.equalFold key go!"hash_revision" then etcdserverpb.hrHrev bs i st
  else etcdserverpb.skipMem bs i st

/-- **`jdec_HashKVResponse(b, i, p, e)`**. -/
def etcdserverpb.hrDec (bs : List w8) (i : Nat) (st : etcdserverpb.HrSt) :
    Option (etcdserverpb.HrSt × Nat) :=
  etcdserverpb.objDec etcdserverpb.hrMember (fun st => { st with err := true }) bs i st

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **The `*ResponseHeader` `hp`, holding `hdr`**: nil for `none`, else pointing to the header. -/
def etcdserverpb.hdrOwn (hp : Loc) : Option etcdserverpb.ResponseHeader → IProp GF
  | none => iprop(⌜hp = null⌝)
  | some h => iprop(hp ↦ h)

/-- **The decoded fields of the `HashKVResponse` `*p`** in the state `st`: its `Header` pointer (holding
`st.hdr`), `Hash`, `CompactRevision`, `HashRevision`. -/
def etcdserverpb.hrOwn (p : Loc) (st : etcdserverpb.HrSt) : IProp GF :=
  iprop(∃ hp : Loc, structFieldRef etcdserverpb.HashKVResponse go!"Header" p ↦ hp ∗
    etcdserverpb.hdrOwn hp st.hdr ∗
    structFieldRef etcdserverpb.HashKVResponse go!"Hash" p ↦ st.hash ∗
    structFieldRef etcdserverpb.HashKVResponse go!"CompactRevision" p ↦ st.crev ∗
    structFieldRef etcdserverpb.HashKVResponse go!"HashRevision" p ↦ st.hrev)

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- `Uint`'s spec over `jUint`: where it is `some r`, `Uint(b, i, mx)` returns `r`. -/
theorem etcdserverpb.wp_jUint (h : models_lab.jsoncodec.Uint.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i mx : w64) (x s : w64) (k : Nat)
    (hmx : 9 ≤ uint.nat mx)
    (hs : etcdserverpb.jUint bs (uint.nat i) (uint.nat mx) = some (x, s, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (App (Val (@! models_lab.jsoncodec.Uint)) (Val #b)) (Val #i)) (Val #mx))
    {{ RET (PairV (PairV #x #s) #(W64 (k : Int))); b ↦*{dq} bs }} := by
  unfold etcdserverpb.jUint at hs
  cases ha : dAt bs (uint.nat i) with
  | none => rw [ha] at hs; cases hs
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at hs
    obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
    dsimp only at hs
    cases he : dEnd bs (JsonScan.skipEnd bs (uint.nat i)) with
    | none => rw [he] at hs; cases hs
    | some k' =>
      rw [he] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain ⟨-, hd, rfl⟩ := dEnd_some he
      exact h b dq bs i mx c hmx hi hc hd

end proof

end EtcdGrove
end Perennial
