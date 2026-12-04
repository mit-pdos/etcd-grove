/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapWalDirWriteable.lean` (B1, 2026-12-04, option (A)):
`fileutil.IsDirWriteable(a.dir)` of the restart's WAL area at the area's file-extension instances, by
`IsDirWriteable.specWal` (stated at every instance: the WAL Link's `fileutil.wp_IsDirWriteableWal`), from the
area's share (`walAreaHeld`: its invariants, its program part `walAreaRes`) and the WAL's pieces at one incarnation
(the files `walDiskAtI`, the free lock token, the directory's half call permission), all given back. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWalDirWriteable
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.IsDirWriteableWal
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem bootstrapWalDirWriteable.wp_proof
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specWal (GF := GF) (hG := hG) walSrvMr) :
    bootstrapWalDirWriteable.spec (GF := GF) (hG := hG) := by
  intro a i d qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, ⟨Hd, #Hn, Hu, Hc⟩, Harea⟩ HΦ
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp, %har⟩
  obtain ⟨hia, hca, hfit⟩ := har
  wp_apply (hW a.R a.jr a.r a.dir go!"wal" i d (1 : Qp).half hia (by have := hfit.1; omega))
    $$ [Hres Hc Hu Hd] as %err ⟨#He, Hres, Hc, Hu, Hd⟩
  · iframe; iframe #
  iapply HΦ
  iframe He Hd Hn Hu Hc
  iunfold walAreaHeld
  iframe Hao Hpath Hres Hcp
  ipureintro; exact ⟨hia, hca, hfit⟩

end proof

end EtcdGrove
end Perennial
