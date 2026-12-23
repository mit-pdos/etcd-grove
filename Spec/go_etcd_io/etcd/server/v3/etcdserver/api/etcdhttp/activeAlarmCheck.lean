/-
`activeAlarmCheck(srv, at)` (`server/etcdserver/api/etcdhttp/health.go`): the check that no alarm of type `at` is active.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.AlarmFacts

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

/-- Of a member whose alarms satisfy `P` (`srvAlarmsP`): the check, however often it runs and on whatever context, reads
some alarms `l` with `P l` and succeeds exactly if none is of type `at`. So where `P` rules `at` out (a deployment that
raises no alarm: `P l` is `l = []`) it always succeeds. It reads the alarm store's map under the store's lock, not the
backend. -/
abbrev etcdhttp.activeAlarmCheck.spec : Prop :=
  ∀ (s : Loc) (at' : w32) (P : AlarmSet → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ etcdhttp.srvAlarmsP s P }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.activeAlarmCheck)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #at'))
  {{ (f : GoFunc), RET #f; ⌜f ≠ func.nil⌝ ∗
      □ ∀ (ctx : GoInterface) (Φ : val → IProp GF),
        (∀ (err : GoInterface) (l : AlarmSet), ⌜P l ∧ (err = interface.nil ↔ ∀ x ∈ l, x.2 ≠ at')⌝ -∗ Φ #err) -∗
        WP (App (Val #f) (Val #ctx)) {{ Φ }} }}

end spec

end EtcdGrove
end Perennial
