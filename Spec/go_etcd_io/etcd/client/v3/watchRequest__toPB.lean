/-
`(*clientv3.watchRequest).toPB()` (`client/v3/watch.go`; the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `wr.toPB()` of a request of a range watch (its filter types `fl` and fragment flag `fr`, I-W): a `*pb.WatchRequest` the
client built and owns (`watchReqLit`, the request model's producer view: #81 S-B for Watch, L1; `run`
makes it the model's message, `pbWatchRequestU_send_intro`, with the bound `Send` needs) holding the
create request of its key, range end, start
revision (the `rev` field, read at any fraction), progress flag and (k8s 7f-3c) previous key-values
flag, with the automatic watch id (`createOf`), its ghost fields any (`sr`, G2's `bd`). -/
abbrev watchRequest.toPB.spec : Prop :=
  ∀ (wr : Loc) (key ed : GoString) (rv : w64) (pn : Bool) (flt : GoSlice) (dq : DFrac) (sr : Bool)
    (bd : Nat) (pk fr : Bool) (fl : List w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      wrF wr go!"key" ↦□ key ∗ wrF wr go!"end" ↦□ ed ∗ wrF wr go!"rev" ↦{dq} rv ∗
      wrF wr go!"progressNotify" ↦□ pn ∗ wrF wr go!"filters" ↦□ flt ∗ flt ↦*□ fl ∗
      wrF wr go!"prevKV" ↦□ pk ∗ wrF wr go!"fragment" ↦□ fr }}
    (App (Val (wr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watchRequest.ty @!! go!"toPB"))
      (Val #()))
  {{ (p : Loc), RET #p; wrF wr go!"rev" ↦{dq} rv ∗
      v3rpc.watchReqLit p (.create (createOf key ed rv pn sr bd pk fr fl)) }}

end spec

end EtcdGrove
end Perennial
