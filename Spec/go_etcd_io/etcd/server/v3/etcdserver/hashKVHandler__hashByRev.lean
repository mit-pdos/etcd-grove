/-
Spec of `(h *hashKVHandler) hashByRev(rev int64) (mvcc.KeyValueHash, int64, error)` (`corrupt.go`): the peers' hash
route's read of the store, attached to the server. Lean-first (no Rocq counterpart); #102 item 6, 2026-12-27.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`h.hashByRev(rev)`** of a hashKV handler `h` of the server `s`, with what a handler attaches with (`srvAttachRes`),
its level-0 token (the hash storage's lock's) and the caller's atomic update of the store's state (`srvApi.auRead γ A`):
the store's answer to `HashByRev(rev)`, or `ErrStopped` if the server is stopping. -/
abbrev hashKVHandler.hashByRev.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (h s : Loc) (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) (nv : Bool) (rev : w64)
    (A : mvcc.api.MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      hkvHandlerOk s γ h ∗ srvApi.auRead γ A ∗ srvAttachRes s γg γ γlv nv ∗ levelTok 0 }}
    (App (Val (h @!! go.GoType.PointerType hashKVHandler.ty @!! go!"hashByRev")) (Val #rev))
  {{ (kh : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (cur : w64) (err : GoInterface),
      RET (PairV (PairV #kh #cur) #err);
      srvAttachRes s γg γ γlv nv ∗
      ((levelTok 0 ∗ mvcc.hashErrOk err ∗ mvcc.api.hashSamplePost A rev kh cur err) ∨
        txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped err ∗ levelTok 0) }}

end spec

end EtcdGrove
end Perennial
