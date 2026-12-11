/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapWALFromSnapshotTorn.lean` (bootstrap restart S6,
2026-12-03, P4): `openWALFromSnapshot`, whose return says the pair it opened at is the files' base
(`bootstrapWALFromSnapshot.torn_false`), which the premise excludes. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshotTorn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem bootstrapWALFromSnapshot.wp_proofTorn
    (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG)) :
    bootstrapWALFromSnapshot.specTorn (GF := GF) (hG := hG) := by
  intro inj cfg bp bdq bb sdq so a id cid σ Hs qp hU hD hN hA hC hP hs
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfiles, Hheld⟩
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  have hO := hOpen false cfg bb.snapshot' sdq so a id cid σ Hs qp hU hD hN hA hC hP
  simp only [Bool.false_eq_true, ite_false] at hO
  ihave Hfiles := walFilesSnapT_TH a id cid σ Hs _ $$ Hfiles
  wp_apply hO $$ [Hsnap Hfiles Hheld]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, Hents, Hreo⟩
  · iframe Hlg Hsnap Hfiles Hheld
  iexfalso
  iapply (bootstrapWALFromSnapshot.torn_false a inj id cid w σ Hs (snapPairOf (so.map SnapC.model)) σr hs)
  iexact Hreo

end proof

end EtcdGrove
end Perennial
