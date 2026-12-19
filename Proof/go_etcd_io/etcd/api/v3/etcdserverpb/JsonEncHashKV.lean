/-
**What jsongen's encoders write for a `HashKVResponse` and its `ResponseHeader`** (#99, helper "http",
2026-12-19): the exact bytes of `jencA_ResponseHeader`, `jenc_P_ResponseHeader` and `jencA_HashKVResponse`
(etcdserverpb's `json_model_gen.go`): an object of the struct's fields in order, every field `omitempty` (a
number field absent at `0`), `int64` by `AppendInt` (`decI64`), `uint64` by `AppendUint` (`decU64`), `uint32`
by `AppendUint` of its `uint64` (`decNat` of its value), the `Header` pointer as `null` or the header's object.
Pure. Lean-first.
-/
module

public import Net.Proof.models_lab.jsoncodec.DecInt
public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.api.v3

section pure
variable [GooseExts]

/-- A member `"key":value` (a plain key, written as it is). -/
def hkvJMember (k v : List w8) : List w8 := [W8 34] ++ k ++ [W8 34, W8 58] ++ v

/-- An object of its members, in order (`{`, members separated by `,`, `}`). -/
def hkvJObj (ms : List (List w8 × List w8)) : List w8 :=
  [W8 123] ++ List.intercalate [W8 44] (ms.map fun m => hkvJMember m.1 m.2) ++ [W8 125]

/-- An `int64` field with `omitempty`: absent at `0`. -/
def hkvOptI (k : List w8) (x : w64) : List (List w8 × List w8) :=
  if x = W64 0 then [] else [(k, models_lab.jsoncodec.decI64 x)]

/-- A `uint32` field with `omitempty`: absent at `0`. -/
def hkvOptU32 (k : List w8) (x : w32) : List (List w8 × List w8) :=
  if x = W32 0 then [] else [(k, models_lab.jsoncodec.decNat x.toNat)]

/-- A `uint64` field with `omitempty`: absent at `0`. -/
def hkvOptU (k : List w8) (x : w64) : List (List w8 × List w8) :=
  if x = W64 0 then [] else [(k, models_lab.jsoncodec.decU64 x)]

/-- The members after the first written one (`first` false: a `,` before each). -/
def hkvJFields : Bool → List (List w8 × List w8) → List w8
  | _, [] => []
  | first, m :: ms => (if first then [] else [W8 44]) ++ hkvJMember m.1 m.2 ++ hkvJFields false ms

theorem hkvJFields_false (ms : List (List w8 × List w8)) :
    hkvJFields false ms = List.flatten (ms.map fun m => [W8 44] ++ hkvJMember m.1 m.2) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [hkvJFields, ih]

theorem hkvIntercalate (sep x : List w8) (xs : List (List w8)) :
    List.intercalate sep (x :: xs) = x ++ (xs.map (sep ++ ·)).flatten := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => rw [List.intercalate_cons_cons, ih]; simp

/-- `hkvJObj` as the encoders build it, member by member. -/
theorem hkvJObj_fields (ms : List (List w8 × List w8)) :
    hkvJObj ms = [W8 123] ++ hkvJFields true ms ++ [W8 125] := by
  unfold hkvJObj
  cases ms with
  | nil => rfl
  | cons m ms =>
    simp only [List.map_cons, hkvJFields, ite_true, List.nil_append, hkvJFields_false, hkvIntercalate,
      List.map_map]
    rfl

/-- `AppendUint` of a `uint32` converted to `uint64`: its value's digits. -/
theorem decU64_setWidth (x : w32) :
    models_lab.jsoncodec.decU64 (BitVec.setWidth 64 x) = models_lab.jsoncodec.decNat x.toNat := by
  unfold models_lab.jsoncodec.decU64
  congr 1

/-- **`jencA_ResponseHeader`'s bytes** of the header `h`. -/
def hkvHdrJson (h : etcdserverpb.ResponseHeader) : List w8 :=
  hkvJObj (hkvOptU go!"cluster_id" h.ClusterId' ++ hkvOptU go!"member_id" h.MemberId' ++
    hkvOptI go!"revision" h.Revision' ++ hkvOptU go!"raft_term" h.RaftTerm' ++
    hkvOptU go!"leader_id" h.LeaderId')

/-- **`jencA_HashKVResponse`'s bytes** of the response `v` whose `Header` points to `h`. -/
def hkvRespJsonV (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader) : List w8 :=
  hkvJObj ([(go!"header", hkvHdrJson h)] ++ hkvOptU32 go!"hash" v.Hash' ++
    hkvOptI go!"compact_revision" v.CompactRevision' ++ hkvOptI go!"hash_revision" v.HashRevision')

/-- **What the checker reads of a peer's `HashKVResponse`**: `Header.Revision` (`cur`), `Hash`,
`CompactRevision`, `HashRevision`. -/
structure HkvAnsM where
  cur : w64
  hash : w32
  crev : w64
  hrev : w64

/-- The answer of a response `v` with header `h`. -/
def hkvAnsOf (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader) : HkvAnsM :=
  ⟨h.Revision', v.Hash', v.CompactRevision', v.HashRevision'⟩

/-- **The bytes of the handler's response** (see the file header): `{"header":{"revision":R},"hash":H,
"compact_revision":C,"hash_revision":V}`, each number field absent at `0`. -/
def hkvJson (x : HkvAnsM) : List w8 :=
  hkvJObj ([(go!"header", hkvJObj (hkvOptI go!"revision" x.cur))] ++
    hkvOptU32 go!"hash" x.hash ++ hkvOptI go!"compact_revision" x.crev ++
    hkvOptI go!"hash_revision" x.hrev)

/-- **The bytes of `HashByRev`'s request** (`json.Marshal(&pb.HashKVRequest{Revision: rev})`): `{"revision":N}`,
or `{}` at `0`. -/
def hkvReqJson (rev : w64) : List w8 := hkvJObj (hkvOptI go!"revision" rev)

end pure

end EtcdGrove
end Perennial
