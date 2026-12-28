/-
What the text of a `*etcdserverpb.TxnRequest` and of its `RequestOp`s reads (`PbModelTextFields`, `String`), and the
redacting stringers of `raft_internal_stringer.go`. A transaction holds operations and an operation may hold a
transaction: `TxnRequest.textRoN n` is a transaction nested at most `n` deep. By hand (`etc/gen-pbtext-proofs.py` has
no oneofs and no recursion).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Compare
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.PutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.DeleteRangeRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An operation's member `u`, a nested transaction read as `T`: nil, or a wrapper of one of the four, read-only. If
`kq = some x`, it is a range or a deletion (or nil) whose text has at most `x` bytes: the strings of the other two are the
redacting stringers' (`requestOpStringer.String`), so no caller needs the length of their text. -/
def RequestOp.unionRo (T : Loc → IProp GF) (u : GoInterface) (kq : Option Nat) : IProp GF :=
  iprop(⌜u = interface.nil⌝ ∨
    (∃ (w q : Loc), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ ∃ c, RangeRequest.textRoK q c ∗ ⌜∀ x, kq = some x → c ≤ x⌝) ∨
    (∃ (w q : Loc), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ PutRequest.textRo q ∗ ⌜kq = none⌝) ∨
    (∃ (w q : Loc), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ ∃ c, DeleteRangeRequest.textRoK q c ∗ ⌜∀ x, kq = some x → c ≤ x⌝) ∨
    (∃ (w q : Loc), ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ T q ∗ ⌜kq = none⌝))

instance RequestOp.unionRo_persistent (T : Loc → IProp GF) [∀ q, Persistent (T q)] (u : GoInterface) (kq : Option Nat) :
    Persistent (RequestOp.unionRo T u kq) := by
  unfold RequestOp.unionRo; infer_instance

/-- **What the text of the `*etcdserverpb.RequestOp` `l` reads**, a nested transaction read as `T`: its member and its
unknown fields, read-only, the latter well-formed; if `k = some c`, the text has at most `c` bytes. -/
def RequestOp.textRoWith (T : Loc → IProp GF) (l : Loc) (k : Option Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (kq : Option Nat) (uf : List w8),
    (∃ u : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ u ∗ RequestOp.unionRo T u kq) ∗
    EtcdPb.pbUfRo etcdserverpb.RequestOp l uf ∗ ⌜WFields 10001 uf⌝ ∗
    ⌜∀ c, k = some c → ∃ x, kq = some x ∧ 40 + x + 64 * uf.length ≤ c⌝)

instance RequestOp.textRoWith_persistent (T : Loc → IProp GF) [∀ q, Persistent (T q)] (l : Loc) (k : Option Nat) :
    Persistent (RequestOp.textRoWith T l k) := by
  unfold RequestOp.textRoWith; infer_instance

/-- **What the text of the `*etcdserverpb.TxnRequest` `l` reads, nested at most `n` deep**: its comparisons, its
operations and its unknown fields, read-only, the latter well-formed. -/
def TxnRequest.textRoN : Nat → Loc → IProp GF
  | 0, _ => iprop(False)
  | n + 1, l => iprop(⌜l ≠ null⌝ ∗
    (∃ (f : GoSlice) (b : List Loc), l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ f ∗ f ↦*□ b ∗
      [∗list] q ∈ b, Compare.textRo q) ∗
    (∃ (f : GoSlice) (b : List Loc), l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ f ∗ f ↦*□ b ∗
      [∗list] q ∈ b, RequestOp.textRoWith (TxnRequest.textRoN n) q none) ∗
    (∃ (f : GoSlice) (b : List Loc), l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ f ∗ f ↦*□ b ∗
      [∗list] q ∈ b, RequestOp.textRoWith (TxnRequest.textRoN n) q none) ∗
    ∃ uf : List w8, EtcdPb.pbUfRo etcdserverpb.TxnRequest l uf ∗ ⌜WFields 10001 uf⌝)

instance TxnRequest.textRoN_persistent (n : Nat) (l : Loc) : Persistent (TxnRequest.textRoN (GF := GF) n l) := by
  induction n generalizing l with
  | zero => unfold TxnRequest.textRoN; infer_instance
  | succ n ih => unfold TxnRequest.textRoN; infer_instance

/-- **What the text of the `*etcdserverpb.TxnRequest` `l` reads.** -/
def TxnRequest.textRo (l : Loc) : IProp GF := iprop(∃ n, TxnRequest.textRoN n l)

instance TxnRequest.textRo_persistent (l : Loc) : Persistent (TxnRequest.textRo (GF := GF) l) := by
  unfold TxnRequest.textRo; infer_instance

end defs

end EtcdGrove
end Perennial
