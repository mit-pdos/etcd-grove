/- The proxy converts a finite request tree into client operations, recursively
normalizing the ranges in both branches, before any branch is chosen. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.DelRequestToOp
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI go_etcd_io.etcd.api.v3

mutual
def proxyOp : txn.TxnOpW → OpT
  | .get o => .leaf (proxyRange o)
  | .put o => .leaf o
  | .delete o => .leaf o
  | .txn cs ts es => .txn OpFull.txnInit cs (proxyOps ts) (proxyOps es)

def proxyOps : List txn.TxnOpW → List OpT
  | [] => []
  | t :: ts => proxyOp t :: proxyOps ts
end

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def atEach {A : Type} (P : Loc → A → IProp GF) (ps : List Loc) (xs : List A) : IProp GF :=
  iprop(⌜ps.length = xs.length⌝ ∗ □ ∀ (i : Nat) (p : Loc) (x : A),
    ⌜ps[i]? = some p⌝ -∗ ⌜xs[i]? = some x⌝ -∗ P p x)

/-- One protobuf oneof, with the recursive transaction case supplied by the caller. -/
def requestWith (child : Loc → List CmpModel → List txn.TxnOpW → List txn.TxnOpW → IProp GF)
    (p : Loc) : txn.TxnOpW → IProp GF
  | .txn cs ts es => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      child r cs ts es))
  | .get o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
      rangeReqAt r o))
  | .put o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
      putReqAt r o))
  | .delete o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
      deleteReqAt r o))

/-- The depth is a proof index. Each transaction consumes one level, with no
fixed limit on the depth or width. FromCompare reads the full frozen comparison. -/
def txnAt : Nat → Loc → List CmpModel → List txn.TxnOpW → List txn.TxnOpW → IProp GF
  | 0, _, _, _, _ => iprop(False)
  | n + 1, r, cs, ts, es => iprop(□ (⌜r ≠ null⌝ ∗
      ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        atEach compareFrozenAt cps cs ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        atEach (requestWith (txnAt n)) sps ts ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        atEach (requestWith (txnAt n)) fps es))

abbrev requestAt (n : Nat) (p : Loc) (op : txn.TxnOpW) : IProp GF :=
  requestWith (txnAt (GF := GF) n) p op

instance requestAt_persistent (n : Nat) (p : Loc) (op : txn.TxnOpW) :
    Persistent (requestAt (GF := GF) n p op) := by
  cases op <;> unfold requestAt requestWith <;> infer_instance

instance txnAt_persistent (n : Nat) (r : Loc) (cs : List CmpModel) (ts es : List txn.TxnOpW) :
    Persistent (txnAt (GF := GF) n r cs ts es) := by
  cases n <;> unfold txnAt <;> infer_instance

end Perennial.EtcdGrove.grpcproxy
end
