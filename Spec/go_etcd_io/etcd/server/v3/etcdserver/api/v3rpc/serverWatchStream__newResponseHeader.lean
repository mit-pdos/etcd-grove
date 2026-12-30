/-
`v3rpc.serverWatchStream.newResponseHeader` (`watch.go`). Lean-first (no Rocq counterpart); the
vocabulary is `v3rpc/InvWatchStream.lean` and `v3rpc/InvWatch.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchWire

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`sws.newResponseHeader(rev)`**: a fresh header, frozen (`EtcdPb.hdrRoC`: protobuf's read-only
message, no unknown fields), with the server's cluster and member ids, the revision `rev`, some term and
leader (#81 S-B for Watch, L3: what the reply's producer law `pbWatchResponseU_send_intro` takes). -/
abbrev v3rpc.serverWatchStream.newResponseHeader.spec : Prop :=
  ∀ (sws : Loc) (r : v3rpc.WRun GF) (Up : Nat → v3rpc.WatchReqM → IProp GF)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) (st : GoInterface) (ci : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.swsIs sws r Up Dn st ci tok cd }}
    (App (Val (sws @!! go.GoType.PointerType v3rpc.serverWatchStream.ty @!! go!"newResponseHeader"))
      (Val #rev))
  {{ (h : Loc), RET #h; ∃ (t l : w64) (c : EtcdPb.HdrC), EtcdPb.hdrRoC h c ∗
      ⌜c.uf = [] ∧ v3rpc.watchHdrToM c = ⟨r.srv.cid, r.srv.mid, rev, t, l⟩⌝ }}

end spec

end EtcdGrove
end Perennial
