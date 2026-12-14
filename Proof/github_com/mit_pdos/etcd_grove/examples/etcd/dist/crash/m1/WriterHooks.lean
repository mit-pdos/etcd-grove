/- I-L, I-B. The live opener at the combined server and writer link. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenSave
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
  [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. The live writer lends the counter for this physical generation.
Its other link stays at the same apply state across the commit. -/
theorem lkCertW_writer (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertW γ (writerLink L γr k0 γl) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1)) := by
  have h := il_commitW_at γ γr k0 (writerLink L γr k0 γl) (by
    intro s
    simp only [writerLink, restLinkAt]
    iintro ⟨HL, ⟨%e, %he, #Hmeta, Hi⟩⟩
    iexists e
    iframe Hi
    isplitr
    · ipureintro; exact he
    iintro Hi
    iframe HL
    iexists e
    iframe Hi Hmeta
    ipureintro; exact he)
  iintro #Hlog
  iunfold lkCertW
  iintro !> %v Hpr
  ihave HW := h v $$ [$Hlog $Hpr]
  iapply commitLkW_wand $$ HW
  iintro !> %m HR
  iapply ilCommitR_split $$ HR

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. This works before the open chooses its future backend names. -/
theorem bootLinkCert_writer (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢ bootLinkCert (writerLink L γr k0 γl) γr k0 := by
  iintro #Hlog
  iunfold bootLinkCert
  iintro !> %γA %π0 %γB
  let γ := γA.withPh (futPhys π0 γB)
  have heq : lkCertW (GF := GF) γ (writerLink L γr k0 γl) (openSeedPr γr k0 π0 γB)
      (ilCert γr k0 (uint.nat π0.m0.1)) =
    lkCertW γ (writerLink L γr k0 γl) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1)) := rfl
  rw [heq]
  iapply lkCertW_writer γ L γr k0 γl $$ Hlog

end link

section hooks
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]


/-- I-L, I-B. At snapshot replacement the server keeps its late slot while the writer
certifies the new physical generation. Use the same certificate as the fresh opener,
at the future backend names, including the case where that generation retires. -/
theorem openSeed_hooksWriter
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) ∗ srvRaftLogInv γr.raft ⊢
      hooksOk P (fun _ => W) (openSeedPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (openSeedHk γr k0 γA π0 P) := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hlog⟩
  ihave #Hcert := bootLinkCert_writer (srvLink γr.raft.raft lw) γr k0 γl $$ Hlog
  iunfold bootLinkCert at Hcert
  iapply (hooksOk_server_futR (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA π0 ci P
    (fun _ => W) bh lgh hP hH (openSeedPr γr k0 π0) (fun _ => ilCert γr k0 (uint.nat π0.m0.1))
    (openSeedHk γr k0 γA π0 P) (openSeedHk γr k0 γA π0 P)
    (fun γB S m hm => openSeed_hHs γr k0 γA π0 P γB S m hm)
    (fun γB st1 st' hs => openSeed_hHk γr k0 γA π0 P hH γB st1 st' hs) (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q hQ)
  iframe H1 H2 H3 H4 H5 H6 H7 H8
  iintro !> %γB
  iapply Hcert $$ %γA %π0 %γB

end hooks

end Perennial.EtcdGrove.etcd_dist.Skel
