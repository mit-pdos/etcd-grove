/-
**The two laws of `AfterStartDefs.lean` from the specs of their functions** (p2-serveclients, 2026-12-28; Lean-first, no Rocq counterpart):

* `osutil.HandleInterrupts.law` from `osutil.HandleInterrupts.spec` (proved over `signal.Notify` at SIGINT and SIGTERM with no signal sent:
  `Proof/go_etcd_io/etcd/pkg/v3/osutil/HandleInterrupts.lean`), since a zap logger is not nil;
* `etcdmain.notifySystemd.law` from `etcdmain.notifySystemd.spec` (proved over `daemon.SdNotify`'s early return), **if the process was launched
  with `NOTIFY_SOCKET` unset**: `etcdmain.notifySocketUnset`, an open decision (B6, `notes/real-startup-plan.md`), stated here and nowhere else.
Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.AfterStartDefs
public import Spec.go_etcd_io.etcd.pkg.v3.osutil.HandleInterrupts
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.notifySystemd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The process was launched with `NOTIFY_SOCKET` unset** (an open decision, B6): then `notifySystemd` notifies nobody. -/
def etcdmain.notifySocketUnset [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt] : Prop :=
  Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = []

/-- `HandleInterrupts.law` from its spec: the logger is not nil. -/
theorem osutil.HandleInterrupts.law_of_spec (h : osutil.HandleInterrupts.spec (GF := GF) (hG := hG)) :
    osutil.HandleInterrupts.law (GF := GF) (hG := hG) := by
  intro lg
  iintro %Φ ⟨Hpkg, Hlg⟩ HΦ
  ihave %hlg := zapLoggerOk_ne_null lg $$ Hlg
  iapply h lg $$ [Hpkg]
  · iframe Hpkg; ipureintro; exact hlg
  iexact HΦ

/-- `notifySystemd.law` from its spec, with `NOTIFY_SOCKET` unset. -/
theorem etcdmain.notifySystemd.law_of_spec [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
    (hns : etcdmain.notifySocketUnset (GF := GF) (hG := hG)) (h : etcdmain.notifySystemd.spec (GF := GF) (hG := hG)) :
    etcdmain.notifySystemd.law (GF := GF) (hG := hG) := by
  intro lg
  iintro %Φ Hpre HΦ
  iapply h lg hns $$ [Hpre]
  · iexact Hpre
  iexact HΦ

end laws

end EtcdGrove
end Perennial
