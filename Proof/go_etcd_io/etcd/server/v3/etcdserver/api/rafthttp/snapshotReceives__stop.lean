/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotReceives__stop.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__stop

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.snapshotReceives.stop.wp_proof :
    rafthttp.snapshotReceives.stop.spec (GF := GF) (hG := hG) := by
  intro s γv γf Sh q0
  wp_start as ⟨#Hs, Hstop⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold snapRecvOk at Hs
  icases Hs with ⟨⟨%γm, #Hmu⟩, #Hsp⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
  iunfold recvLockP at HP
  icases HP with ⟨%st, stopped, Hf, Hrest⟩
  iunfold recvStop at Hstop
  ihave %Hst := ghostVar_agree γf _ _ _ _ $$ Hstop Hf
  subst Hst
  imod ghostVar_update_halves true γf _ _ $$ Hstop Hf with ⟨-, Hf⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hrest with ⟨%n, %q, %P, Had, Hsh, Himp⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped Hf]
  · inext; iunfold recvLockP; iexists true
    iframe stopped Hf
    simp only [↓reduceIte]; itrivial
  (try wp_auto)
  iapply wp_ncfupd_post _ _ (by rfl)
  wp_apply recvJoin.wp_Wait γv _ n P $$ [$Had] as ⟨HP, -⟩
  (try wp_auto)
  iapply ncfupd_wand
  isplitl [Himp HP Hsh]
  · iapply Himp $$ HP Hsh
  iintro H
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
