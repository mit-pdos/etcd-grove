/-
Proof of `EtcdServer.StopNotify.law` (`Proof/go_etcd_io/etcd/server/v3/etcdmain/StartEtcdDefs.lean`): `return s.done` (`server/etcdserver/server.go`).
Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

theorem EtcdServer.StopNotify.wp_proof : EtcdServer.StopNotify.law (GF := GF) (hG := hG) := by
  intro srv ch
  wp_start as #Hf
  wp_auto
  iapply HΦ
  ipureintro
  trivial

end proof

end EtcdGrove
end Perennial
