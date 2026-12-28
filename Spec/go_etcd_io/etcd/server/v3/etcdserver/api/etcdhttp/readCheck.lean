/-
`readCheck(srv, serializable)` (`server/etcdserver/api/etcdhttp/health.go`): the check that a read succeeds
(`serializable_read` of `/livez` and `/readyz`, `linearizable_read` of `/readyz`). Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- The check of a started member's server, with auth on or off (`healthReadSrv`). It
may run any number of times, on any context and with one read call's resources (`healthCall`, given back). At
`fl = false` (auth off, and a server that is never stopped) the serializable check never fails, not even on a done
context, and the linearizable one fails only with the read index's error (`readErrIs`: the context's own, `ErrStopped`,
`ErrLeaderChanged`, `ErrTimeout`). At `fl = true` either may also fail with `ErrStopped`, or, with auth on, be refused with
an error of the auth package (`healthReadErr`); with auth on the read runs as root under a token of this call's own. In all cases the linearizable one's success means that this member has applied the log at least up to
`c`, any index known committed before the call (`healthReadOk`). -/
abbrev etcdhttp.readCheck.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (serializable : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ etcdhttp.healthReadSrv s E ρ γr fl }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.readCheck)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #serializable))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ ∗
      □ ∀ (ctx : GoInterfaceOk) (γg : GoNames) (nv : Bool) (c : w64) (Q : List EntryModel → IProp GF) (F : mvcc.Log),
        {{ etcdhttp.healthCtx ctx ∗ etcdhttp.healthCall s E γr c fl γg nv ∗ kvDep γr.kv Q ∗ srvApi.kvLogLb E.γs F }}
          (App (Val #f) (Val #(GoInterface.ok ctx)))
        {{ (err : GoInterface), RET #err; etcdhttp.healthCall s E γr c fl γg nv ∗
            ((⌜err = GoInterface.nil⌝ ∗ etcdhttp.healthReadOk E γr c F Q serializable) ∨
              etcdhttp.healthReadErr fl serializable err) }} }}

end spec

end EtcdGrove
end Perennial
