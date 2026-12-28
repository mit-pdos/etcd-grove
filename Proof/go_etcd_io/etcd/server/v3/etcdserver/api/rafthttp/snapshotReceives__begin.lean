/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotReceives__begin.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotReceives__begin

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

theorem rafthttp.snapshotReceives.begin.wp_proof :
    rafthttp.snapshotReceives.begin.spec (GF := GF) (hG := hG) := by
  intro s γv γf Sh q0
  wp_start as ⟨#Hs, Htick⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold snapRecvOk at Hs
  icases Hs with ⟨⟨%γm, #Hmu⟩, #Hlaw⟩
  iunfold recvShareLaw at Hlaw
  icases Hlaw with ⟨#Hsp, #Hjn⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
  iunfold recvLockP at HP
  icases HP with ⟨%st, stopped, Hf, Hrest⟩
  (try wp_auto)
  cases st with
  | true =>
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped Hf Hrest]
    · inext; iunfold recvLockP; iexists true; iframe
    (try wp_auto)
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Htick
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hrest with ⟨%n, %q, %P, Had, Hsh, Himp⟩
    icases Hsp $$ Hsh with ⟨Hsh1, Hsh2⟩
    (try wp_auto)
    wp_apply recvJoin.wp_Add (Sh q.half) γv _ n P $$ [$Had $Htick] as ⟨Had, Hdone⟩
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk stopped Hf Had Hsh1 Himp]
    · inext; iunfold recvLockP; iexists false
      iframe stopped Hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists n + 1, q.half, iprop(P ∗ Sh q.half)
      iframe Had Hsh1
      iintro ⟨HP, H1⟩ H2
      iapply ncfupd_bind
      isplitl [H1 H2]
      · iapply Hjn $$ H1 H2
      iintro H
      iapply Himp $$ HP H
    (try wp_auto)
    iapply HΦ
    simp only [↓reduceIte]
    iexists q.half
    iframe Hsh2
    -- the returned function: the wait group's `Done`
    iunfold recvEndOk
    iintro %Ψ Hsh HΨ
    wp_apply recvJoin.wp_Done γv _ _ $$ [$Hdone $Hsh] as Htick
    iapply HΨ $$ Htick

end proof

end EtcdGrove
end Perennial
