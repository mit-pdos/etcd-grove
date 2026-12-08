/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/raftNode__tick.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.ReceiptTactics
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__tick
public import Perennial.Proof.time

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem raftNode.tick.wp_proof : raftNode.tick.spec (GF := GF) (hG := hG) := by
  intro E γ r
  wp_start as #Hr
  imod machineClockLb_min with #Hmclk
  iunfold isRaftNode at Hr
  iNamed Hr
  iunfold isRaftNodeIfc at Hni
  icases Hni with ⟨%ni, %Hnieq, -, -, -, -, #HTick, -⟩
  subst Hnieq
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard mu (rnTickInv r) $$ [$Hsync $Hmug] as ⟨Hl, HP⟩
  rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Tick")]
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Tick")]
  wp_auto
  wp_apply HTick $$ []
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t -
  iunfold rnTickInv at HP
  icases HP with ⟨%t0, Hts⟩
  wp_auto
  wp_apply sync.RWMutex.wp_Unlock_guard mu (rnTickInv r) $$ [$Hsync $Hl Hts]
  · iunfold rnTickInv
    iexists t
    iexact Hts
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
