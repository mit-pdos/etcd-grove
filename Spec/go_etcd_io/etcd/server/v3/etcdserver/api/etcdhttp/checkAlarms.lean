/-
`checkAlarms(lg, srv, excludedAlarms)` (`server/etcdserver/api/etcdhttp/health.go`): `/health`'s check of the alarms.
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

/-- Of a member whose alarms satisfy `P` (`srvAlarmsP`), with the exclusion set `m` (only read): it reads some alarms `l`
with `P l`, and answers healthy, with nothing excluded only if `l` is empty, or unhealthy for one of `l`'s alarms, with that
alarm's reason. So where `P l` is `l = []` (a deployment that raises no alarm) it is healthy. (Which of `l`'s alarms the
names in `m` exclude is not said: `AlarmType.String`'s spec does not name the string.) It reads the alarm store's map under
the store's lock, not the backend. -/
abbrev etcdhttp.checkAlarms.spec : Prop :=
  ∀ (lg s em : Loc) (m : GMap GoString Unit) (dq : DFrac) (P : AlarmSet → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.srvAlarmsP s P ∗ em ↦${dq} m }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAlarms)) (Val #lg)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #em))
  {{ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) (l : AlarmSet), RET #h; em ↦${dq} m ∗
      ⌜P l ∧ ((h = ⟨go!"true", go!""⟩ ∧ (m = ∅ → l = [])) ∨
        ∃ x ∈ l, h = ⟨go!"false", etcdhttp.alarmReason x.2⟩)⌝ }}

end spec

end EtcdGrove
end Perennial
