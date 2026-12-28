/-
What the redacting stringers of `raft_internal_stringer.go` read of a put, an operation and a transaction, with a bound
on the length of the string (`strings.Join` needs one). A comparison's is `Compare.textRoK`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.TxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Loggable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `NewLoggablePutRequest` reads of the `*PutRequest` `l`, its text at most `k` bytes**: the exported fields
and the key's bytes, read-only (of the value only the slice, for its length). -/
def PutRequest.redactRoK (l : Loc) (k : Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (b : List w8) (lease : w64) (pk iv il : Bool),
    l.[etcdserverpb.PutRequest, go!"Key"] ↦□ ksl ∗ ksl ↦*□ b ∗
    l.[etcdserverpb.PutRequest, go!"Value"] ↦□ vsl ∗
    l.[etcdserverpb.PutRequest, go!"Lease"] ↦□ lease ∗
    l.[etcdserverpb.PutRequest, go!"PrevKv"] ↦□ pk ∗
    l.[etcdserverpb.PutRequest, go!"IgnoreValue"] ↦□ iv ∗
    l.[etcdserverpb.PutRequest, go!"IgnoreLease"] ↦□ il ∗
    ⌜200 + 4 * b.length ≤ k⌝)

instance PutRequest.redactRoK_persistent (l : Loc) (k : Nat) : Persistent (PutRequest.redactRoK (GF := GF) l k) := by
  unfold PutRequest.redactRoK; infer_instance

/-- **What `requestOpStringer.String` reads of the `*RequestOp` `l`, its string at most `k` bytes**, a nested transaction
read as `R`: a put or a transaction redacted, any other operation as its text. -/
def RequestOp.redactWith (R : Loc → Nat → IProp GF) (l : Loc) (k : Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ u : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ u ∗
    ((∃ (w q : Loc) (c : Nat), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w⌝ ∗
        w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ PutRequest.redactRoK q c ∗ ⌜20 + c ≤ k⌝) ∨
     (∃ (w q : Loc) (c : Nat), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w⌝ ∗
        w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ R q c ∗ ⌜20 + c ≤ k⌝) ∨
     (⌜u = interface.nil ∨
        (∃ w : Loc, u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w) ∨
        (∃ w : Loc, u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w)⌝ ∗
       RequestOp.textRoWith TxnRequest.textRo l (some k))))

instance RequestOp.redactWith_persistent (R : Loc → Nat → IProp GF) [∀ q c, Persistent (R q c)] (l : Loc) (k : Nat) :
    Persistent (RequestOp.redactWith R l k) := by
  unfold RequestOp.redactWith; infer_instance

/-- **What `txnRequestStringer.String` reads of the `*TxnRequest` `l`, nested at most `n` deep, its string at most `k`
bytes**: its comparisons and operations, each with a bound `c` on its string (and one byte for the separator). -/
def TxnRequest.redactN : Nat → Loc → Nat → IProp GF
  | 0, _, _ => iprop(False)
  | n + 1, l, k => iprop(⌜l ≠ null⌝ ∗ ∃ (s1 s2 s3 : GoSlice) (b1 b2 b3 : List Loc) (k1 k2 k3 : List Nat),
    l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ b1 ∗ ([∗list] q;c ∈ b1;k1, Compare.textRoK q c) ∗
    l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ b2 ∗
      ([∗list] q;c ∈ b2;k2, RequestOp.redactWith (TxnRequest.redactN n) q c) ∗
    l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ b3 ∗
      ([∗list] q;c ∈ b3;k3, RequestOp.redactWith (TxnRequest.redactN n) q c) ∗
    ⌜40 + (k1.map (· + 1)).sum + (k2.map (· + 1)).sum + (k3.map (· + 1)).sum ≤ k⌝)

instance TxnRequest.redactN_persistent (n : Nat) (l : Loc) (k : Nat) :
    Persistent (TxnRequest.redactN (GF := GF) n l k) := by
  induction n generalizing l k with
  | zero => unfold TxnRequest.redactN; infer_instance
  | succ n ih => unfold TxnRequest.redactN; infer_instance

end defs

end EtcdGrove
end Perennial
