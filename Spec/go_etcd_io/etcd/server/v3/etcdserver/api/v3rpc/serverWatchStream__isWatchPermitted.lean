/-
`v3rpc.serverWatchStream.isWatchPermitted` (`watch.go`). Lean-first (no Rocq counterpart); the
vocabulary is `v3rpc/InvWatchStream.lean` and `v3rpc/InvWatch.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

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

/-- **`sws.isWatchPermitted(wcr)`** with the auth store's reader resource: the auth info of the
stream's context, then the auth store's `IsRangePermitted` of the request's range: an error the
apply package's `applyErrIs` describes (`nil`: permitted). 2026-10-23 (auth plan A1): permitted
only with, for some auth info (the stream's context's, or the empty one), that info's read
permission class of the watch's range (`apply.classRes`, with auth on: `classOk`).
With auth on, a passed check's principal is moreover the anonymous one or bound to the request's
token (`infoBoundT`; the auth-mode merge, 2026-10-29: `spec` and `boundSpec` one spec).
G2 (2026-10-30): at a bound `n` on the auth store's published index (`authPubLbM`), with the store's
lower-bound check (`srvAuthLb`, as `Range`'s), the class is at states no older than `n`
(`classResFrom`); at `n = 0` it is the plain class (`classResFrom_zero`).
(auth-guard-completeness, 2026-11-14) On an error, why (`permWhy`, the RBAC class): with auth on, the
request side's reasons, or, for the principal it gave (`AuthInfo{}` when none, or one bound to the
stream's context), `isOpPermitted`'s refusal at states no older than `n`, each error tied to its case
(`auth.permRefusalFrom`). The anonymous principal's `ErrUserEmpty` covers a race with `AuthEnable`:
`AuthInfoFromCtx` reads the flag `false` (`store.go:1073`), `isOpPermitted` then `true` (`store.go:864`),
and a client with a valid token is refused (`nonissues/etcd-admin-check-authenable-race.md`).
(#102 item 6, 2026-12-22) On an error, instead of `permWhy`, the auth store may be closed: the server has
stopped (`auth.authStopped`). -/
abbrev v3rpc.serverWatchStream.isWatchPermitted.spec : Prop :=
  ∀ (sws : Loc) (r : v3rpc.WRun GF) (Up : Nat → v3rpc.WatchReqM → IProp GF)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) (st : GoInterface) (ci : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (wcr : Loc) (ks es : GoSlice) (k e : List w8)
    (dk de : DFrac) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.swsIs sws r Up Dn st ci tok cd ∗ r.srv.E.RD ∗
      srvAuthLb r.srv.s r.srv.E ∗ □ auth.authPubLbM r.srv.E.authMode n ∗
      structFieldRef etcdserverpb.WatchCreateRequest go!"Key" wcr ↦{dk} ks ∗ ks ↦*□ k ∗
      structFieldRef etcdserverpb.WatchCreateRequest go!"RangeEnd" wcr ↦{de} es ∗ es ↦*□ e ∗
      ⌜k.length < 2 ^ 63 - 1⌝ }}
    (App (Val (sws @!! go.GoType.PointerType v3rpc.serverWatchStream.ty @!! go!"isWatchPermitted"))
      (Val #wcr))
  {{ (err : GoInterface), RET #err; r.srv.E.RD ∗
      structFieldRef etcdserverpb.WatchCreateRequest go!"Key" wcr ↦{dk} ks ∗
      structFieldRef etcdserverpb.WatchCreateRequest go!"RangeEnd" wcr ↦{de} es ∗
      applyErrIs err ∗
      (∀ _ : err = GoInterface.nil, ∃ info,
        apply.classResFrom r.srv.E.authMode n info [(k, e, auth.PermType.read)] ∗
        □ (⌜r.srv.E.authMode.isOn = true⌝ →
          v3rpc.infoBoundT (srvTLSId r.srv.s) r.srv.E.authMode tok info)) ∗
      (∀ _ : err ≠ GoInterface.nil, (∃ info,
        permWhy r.srv.s r.srv.E.authMode n tok err info k e .read) ∨
        auth.authStopped r.srv.E.authMode err) }}

end spec

end EtcdGrove
end Perennial
