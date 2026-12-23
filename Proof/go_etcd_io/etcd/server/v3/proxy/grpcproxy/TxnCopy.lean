module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnModel
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Read access required by the proxy's shallow copy. The wrapper and the
pointer are the ones read by GetRequestRange. -/
def copyAt (p : Loc) : txn.TxnOpW → IProp GF
  | .get _ => iprop(□ ∀ (w r : Loc),
      p.[etcdserverpb.RequestOp, go!"Request"] ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w : GoInterface) -∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ r -∗
      ∃ (v : etcdserverpb.RangeRequest) (uf : List w8), r ↦□ v ∗
        v.unknownFields' ↦*□ uf ∗ ⌜ufWire rangeReqSchema uf⌝)
  | _ => iprop(True)

instance copyAt_persistent (p : Loc) (o : txn.TxnOpW) : Persistent (copyAt (GF := GF) p o) := by
  cases o <;> simp only [copyAt] <;> infer_instance

/-- Once the response selects a branch, use the slice loaded by the handler
to obtain the complete RangeRequest for every range in that branch. -/
def copiesAt (l : Loc) (ts es : List txn.TxnOpW) : IProp GF :=
  iprop(□ ∀ (ok : Bool) (sl : GoSlice) (qs : List Loc),
    structFieldRef etcdserverpb.TxnRequest (if ok then go!"Success" else go!"Failure") l ↦□ sl -∗
    sl ↦*□ qs -∗ atEach copyAt qs (if ok then ts else es))

instance copiesAt_persistent (l : Loc) (ts es : List txn.TxnOpW) :
    Persistent (copiesAt (GF := GF) l ts es) := by unfold copiesAt; infer_instance

end Perennial.EtcdGrove.grpcproxy
