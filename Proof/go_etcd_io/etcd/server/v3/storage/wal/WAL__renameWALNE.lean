/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWALNE.lean`'s `WAL.renameWAL.specNE`
(`wal.Create.specNE`'s): `WAL__renameWAL.lean`'s proof where the file system does not fail (`FsNoErr`) and the paths
fit, its three error arms unreachable: `RemoveAll(w.dir)` of the absent `nm` returns `nil`
(`os.RemoveAll.specAbsentNNE`), the rename's error contradicts `os.Rename.specDirSnc`'s witness, and `OpenDir(w.dir)`
returns `nil` (`fileutil.OpenDir.specNE`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__renameWALNE
public import Spec.os.RemoveAllAbsentNNE
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- See the file header. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.wp_proofNE (P : WalPbIn GF)
    (Mr : WalMarshal)
    (wp_RmAbsNNE : os.RemoveAll.specAbsentNNE (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.specDirSnc (GF := GF) (hG := hG))
    (wp_nfp : go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline.spec (GF := GF) (hG := hG))
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.specNE (W := W) P Mr := by
  intro R jr J r dir nm tmp N h lb qp dq w lg mds md e lt f snapi enti fd fname d c off U Sp SpR UH hok
    hfs hrfit htfit hnfit
  obtain ⟨hin, hdl, hnm, htmp, hne, hNnm, hNt, htJ, hnmA, hSp, hU⟩ := hok
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, #Hlb, HN, Hau, HSp, Htmps, Hpre, Hlk, Hfp, Hdf⟩
  have hdc := dir_child hin
  subst hdc
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hzap, Hdir, Hpre⟩
  try wp_auto
  wp_apply wp_RmAbsNNE r nm jr R qp N (DFrac.own (1 : Qp).half) h 1 hnm hNnm hnmA hfs hrfit hnfit
    $$ [Hp HN Hperm] as ⟨Hp, HN, Hperm⟩
  · iframe; iframe #
  try wp_auto
  wp_apply wp_Rename r tmp nm jr J N R qp h (1 : Qp).half (1 : Qp).half lb U htmp hnm hNt hNnm hne htJ
    hnmA (Qp.half_add_half 1) $$ [Hp Hperm HN Hau] as %err ⟨Hp, Hperm, %o, %ho, HU, Hout⟩
  · iframe; iframe #
  cases err
  case ok ei =>
    -- the rename failed: impossible, the file system does not fail and both names fit
    exact absurd ⟨FsNoErr.on hfs, htfit, hnfit⟩ (ho.2.2 (by intro hc; cases hc))
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
  -- committed: the spine law at a step after the rename
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  ihave Hlaw := hSp
  imod Hlaw $$ %x HSp Hnc HU Hout with ⟨Hnc, HU, Hs1, Hs2, HSpR, #Hwk, Hpk⟩
  iframe Hnc
  imodintro
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hseg := wal.walInit_segSize $$ Hwi
  iunfold walTmpsRes at Htmps
  iunfold walTmps at Htmps
  icases Htmps with ⟨Ht0, Ht1, -⟩
  icases osPathS_callKey R r _ jr $$ Hp with ⟨Hp, %hkc⟩
  ihave Hperm : osCallPerm (callKey R r) ((1 : Qp).half + (1 : Qp).half) $$ [Hperm]
  · rw [Qp.half_add_half]; iexact Hperm
  icases (osCallPerm_split _ _ _).1 $$ Hperm with ⟨Hperm1, Hperm2⟩
  icases osCallPerm_halfSplit _ (1 : Qp).half $$ Hperm1 with ⟨Hperm1, Hperm3⟩
  try wp_auto
  have hdl' : (child r nm).length < 2 ^ 60 := by omega
  wp_apply wp_nfp lg (child r nm) (W64 64000000) R dq J (by decide) (by decide) hdl' (by decide)
    $$ [Hperm1 Hs1 Ht0 Hpk] as %fp ⟨%hfp, %γ, Hpipe, Hmain⟩
  · iframe; iframe #; unfold pipeRes; rw [hkc nm]; iframe
  try wp_auto
  wp_apply wp_OpenDir (child r nm) R J dq (1 : Qp).half (FsNoErr.on hfs) hnfit $$ [Hs2 Hperm2]
    as %df %err ⟨Hs2, Hperm2, %dfd, %herr, Hdf1, Hdfd⟩
  · rw [hkc nm]; iframe; iframe #
  rw [hkc nm]
  subst herr
  try wp_auto
  iapply HΦ
  unfold renameWALPostNE
  iframe Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists x, fp, γ, (W64 64000000), df, dfd
  isplitr
  · ipureintro; exact hfp
  iframe
  iunfold walPreIn
  iexists locks
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
