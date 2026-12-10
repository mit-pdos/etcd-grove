/-
`(*WAL).renameWAL` over `fsExt`: the proof (W4 of `notes/wal-fsext-plan.md`, sixteenth session; spec
`Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__renameWAL.lean`). No `sorry`. The callees'
specs are its hypotheses: `os.RemoveAll.specAbsentN` (`CreateCallees.lean`), `os.Rename.specDirSnc`,
`newFilePipeline.spec`, `fileutil.OpenDir.specNE`. Every error exit is unreachable under the spec's
premise (`FsNoErrAt (r/nm)`, `r/nm.tmp` fits), so the post's error arms (with their witness `¬ FsNoErr`,
#85 A6.1, 2026-12-10) are never produced: `RemoveAll(w.dir)` returns `nil` (`specAbsentN`'s witness),
`OpenDir(w.dir)` too (`specNE`). The rename's error branch (`errors.As`, then
`renameWALUnlock`) is unreachable under the spec's premise that the file system does not fail on the WAL's
name and both names fit (`os.Rename.specDirSnc`'s error witness; ledger 2026-11-21: `renameWALUnlock.spec`,
a hypothesis until then, was false as stated). The spine law runs at the step after a committed rename. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__renameWAL
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateCallees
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

theorem walTmpsRes_split' (j : Ino) :
    walTmpsRes (hG := hG) j ⊢ tmpClaim (hG := hG) j (pipeTmp 0) ∗ tmpClaim (hG := hG) j (pipeTmp 1) := by
  unfold walTmpsRes walTmps
  iintro ⟨H0, H1, -⟩
  iframe

/-- **An `osAUnc` committed with no effect**: when the update's input gives its output for the outcome
`none`, the update gives its result `Q none` (at a program step, with the generation's `notCrashed`). -/
theorem osAUnc_none {A : Type} (α : IProp GF) (β Q : Option A → IProp GF) (hb : α ⊢ β none) :
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ osAUnc α β Q ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q none := by
  iintro Hnc Hau
  ihave Hacc := osAUnc_unfold α β Q $$ Hau
  unfold osAUncPre
  imod (fupd_mask_subseteq (show osAuMask ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)) with Hmc
  imod Hacc $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  icases Hcl with ⟨-, Hco⟩
  ihave Hβ := hb $$ Hα
  imod Hco $$ %none Hβ with HQ
  imod Hmc
  imodintro
  iframe

theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.wp_proof (P : WalPbIn GF)
    (Mr : WalMarshal)
    (wp_RmAbsN : os.RemoveAll.specAbsentN (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.specDirSnc (GF := GF) (hG := hG))
    (wp_nfp : go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline.spec (GF := GF) (hG := hG))
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.spec (W := W) P Mr := by
  intro R jr J r dir nm tmp N h lb qp dq w lg mds md e lt f snapi enti fd fname d c off U Sp SpR UH hok
    hnoerr
  have hok' := hok
  obtain ⟨hin, hdl, hnm, htmp, hne, hNnm, hNt, htJ, hnmA, hSp, hU⟩ := hok
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, #Hlb, HN, Hau, HSp, Htmps, Hpre, Hlk, Hfp, Hdf⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, #Herrs, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩
  have hdc := dir_child hin
  subst hdc
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hzap, Hdir, Hpre⟩
  try wp_auto
  wp_apply wp_RmAbsN r nm jr R qp N (DFrac.own (1 : Qp).half) h 1 hnm hNnm hnmA $$ [Hp HN Hperm]
    as %err ⟨Hp, HN, Hperm, %hrm, -⟩
  · iframe; iframe #
  -- `RemoveAll(w.dir)` of the absent `nm` returns `nil`: the file system does not fail on `r/nm`
  obtain rfl := hrm ⟨hnoerr.1, hnoerr.2.2⟩
  try wp_auto
  wp_apply wp_Rename r tmp nm jr J N R qp h (1 : Qp).half (1 : Qp).half lb U htmp hnm hNt hNnm hne htJ
    hnmA (Qp.half_add_half 1) $$ [Hp Hperm HN Hau] as %err ⟨Hp, Hperm, %o, %ho, HU, Hout⟩
  · iframe; iframe #
  cases err
  case ok ei =>
    -- the rename failed: impossible, the file system does not fail on the WAL's name (the retry,
    -- `renameWALUnlock`, is unreachable)
    exact absurd hnoerr (ho.2.2 (by intro hc; cases hc))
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
  icases walTmpsRes_split' J $$ Htmps with ⟨Ht0, Ht1⟩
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
  wp_apply wp_OpenDir (child r nm) R J dq (1 : Qp).half hnoerr.1 hnoerr.2.2 $$ [Hs2 Hperm2]
    as %df %err ⟨Hs2, Hperm2, %dfd, %herr, Hdf1, Hdfd⟩
  · rw [hkc nm]; iframe; iframe #
  rw [hkc nm]
  try wp_auto
  subst herr
  iapply HΦ
  unfold renameWALPost
  iframe Hp
  ileft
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
