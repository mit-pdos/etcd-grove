/-
A server of our deployments has no alarm, from its reader's view: what the health checks take (`srvAlarmsP s (· = [])`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.AlarmFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **No alarm is ever raised on a server of ours**: its reader's view has the alarm store at `(· = [])` (`srvStatusRO`),
so every call of `s.Alarms()` returns an empty slice. -/
theorem etcdhttp.srvAlarmsP_none_of_read (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (au : Bool)
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ⊢
      etcdhttp.srvAlarmsP s (· = []) := by
  iintro ⟨#Hpkg, #H⟩
  iunfold isServerReadM at H
  icases H with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hs, -⟩
  iunfold srvStatusRO at Hs
  icases Hs with ⟨-, ⟨%al, #Hal, #Hst⟩, -⟩
  iapply etcdhttp.srvAlarmsP_mono s (P := fun l => ∃ S : AlarmSet, S = [] ∧ l.Perm S)
    (fun l h => by obtain ⟨S, rfl, h⟩ := h; exact List.perm_nil.1 h)
  iapply etcdhttp.srvAlarmsP_of_store hAlarms s al (· = [])
  iframe #

end laws

end EtcdGrove
end Perennial
