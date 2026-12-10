/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapWalDirWriteable.lean` (B1, 2026-12-04, option (A)):
`fileutil.IsDirWriteable(a.dir)` of the restart's WAL area at the area's file-extension instances, by
`IsDirWriteable.spec` (stated at every instance: the WAL Link's `fileutil.wp_IsDirWriteable`) with the WAL
invariant's lender, pinned and released around the call (`WalFs.walTouch_pin`, `TouchLend.lean`; hNS H7, N2-os
item 5 rev. 9: the WAL-level probe spec deleted), from the
area's share (`walAreaHeld`: its invariants, its program part `walAreaRes`) and the WAL's pieces at one incarnation
(the files `walDiskAtI`, the free lock token, the directory's half call permission), all given back. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWalDirWriteable
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TouchLend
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

/-- (B4-R R9, 2026-12-06) **An exclusively held WAL state gives the probe's pin its crash-aware update** (`WalFs.walTouch_pin`): committed
at once, unchanged, with the state back (`au_own`'s pattern, the generation's token framed). -/
theorem walDiskAtI_auNc [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF]
    (dir : GoString) (i : Nat) (d : WalDur) :
    WalFs.walDiskAtI dir i d ⊢ (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir i o }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜o ≠ none⌝ ∗
          WalFs.walDiskAtI dir i d }>) := by
  iintro Hd Hnc
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hclose with -
    imodintro
    iframe Hnc; iunfold WalFs.walDiskAtI; iexact Hd
  · iintro Hd
    imod Hclose with -
    imodintro
    iframe Hnc
    isplitr
    · ipureintro; simp
    iunfold WalFs.walDiskAtI; iexact Hd

theorem bootstrapWalDirWriteable.wp_proof
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG)) :
    bootstrapWalDirWriteable.spec (GF := GF) (hG := hG) := by
  intro a i d qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro %Φ ⟨#Hpkg, ⟨Hd, #Hn, Hu, Hc⟩, Harea⟩ HΦ
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp, %har⟩
  obtain ⟨hia, hca, hfit⟩ := har
  ihave Hau := walDiskAtI_auNc a.dir i d $$ Hd
  -- the pin (`WalFs.walTouch_pin`), at the call's first step; the release after it
  iapply wp_ncfupd_post _ _ rfl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod WalFs.walTouch_pin walSrvMr a.R a.jr a.r a.dir go!"wal" i (fun _ => WalFs.walDiskAtI a.dir i d) hia
    $$ Hao Hres Hu Hau Hnc with ⟨Hnc, #Hos, #Hsi, %J, %X, %hJ, %q, %I, %hbX, Hp, Hq, HLd, #HL, Ht, Hrel⟩
  imodintro
  iframe Hnc
  wp_apply (hW a.dir a.R J (DFrac.own q) (.except X) WalFs.qQuarter ((1 : Qp).half + WalFs.qQuarter) (1 : Qp).half
      hJ (WalFs.walTouchLd a.dir I J X) (by have := hfit.1; omega) hbX WalFs.touch_quarter_three)
    $$ [Hp Hc Hq HLd Ht] as %err ⟨#He, Hp, Hc, %hJ', Hq, HLd, Ht, -⟩
  · iframe; iframe #
  iintro Hnc
  imod Hrel $$ %hJ' Hp Hq HLd Ht Hnc with ⟨Hnc, Hres, Hu, %o, Hd⟩
  imodintro
  iframe Hnc
  iapply HΦ
  iframe He Hd Hn Hu Hc
  iunfold walAreaHeld
  iframe Hao Hpath Hres Hcp
  ipureintro; exact ⟨hia, hca, hfit⟩

end proof

end EtcdGrove
end Perennial
