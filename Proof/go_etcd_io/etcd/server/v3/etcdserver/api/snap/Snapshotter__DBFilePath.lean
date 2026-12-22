/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__DBFilePath.lean` over the real body
(`server/etcdserver/api/snap/db.go:102-119`; #102 item 12, 2026-12-22; until then the trust-boundary axiom
`snap.Snapshotter.DBFilePath.implOk`): the directory listed (`fileutil.ReadDir`), the path made (`dbFilePath`) and
its name found by `os.Stat` (`fileutil.Exist`), over the claim on the name, read at its fraction. At the program's
file system (`backend.theFs`) neither call fails on a path that fits (`FsNoErrAll`), so the error returns, the
warning and `ErrNoDBSnapshot`, are not reached.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__dbFilePath
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.os.StatNE

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

theorem snap.Snapshotter.DBFilePath.wp_proof
    (wp_dbFilePath : snap.Snapshotter.dbFilePath.spec (GF := GF) (hG := hG))
    (wp_ReadDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG))
    (wp_Exist : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG) := by
  intro ss sd id q j b h i
  wp_start as ⟨#Hss, Hnm⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · isimp only [onFs_none hfs] at Hnm
    iexfalso; iexact Hnm
  letI := S; letI := ok; letI := has
  simp only [onFs_some hfs]
  iunfold nameAtFQH at Hnm
  icases Hnm with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  -- the claim's directory is the snapshotter's
  have hd : d = sd := by
    have hq := congrArg parentOf hpath
    rw [show snapDBPath sd id = Fs.child sd (snapDBName id) from rfl,
      Fs.parentOf_child' _ _ (snapDBName_nameOk id), Fs.parentOf_child' _ _ hb] at hq
    exact (Option.some.inj hq).symm
  subst hd
  have hfd : Fs.PathFits d := Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
  obtain ⟨Sio, hino, hpS, h1, h2⟩ := ne.ok
  have hned : Fs.FsNoErrOn (· = d) := ⟨Sio, hino, h1, h2, fun p _ => hpS p⟩
  have hnei : Fs.FsNoErrIno := ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩
  have hnef : Fs.FsNoErrAt (Fs.child d b) := ⟨⟨Sio, hino, h1, h2, fun p _ => hpS p⟩, by rw [← hpath]; exact hfit⟩
  have hlen : d.length < 2 ^ 60 := by have := hfd; simp [Fs.PathFits] at this; omega
  ihave %hcl := WalFs.osPathS_cleanAbs' R d dq j $$ Hp
  ihave #Hssc := Hss
  iunfold isSnapshotter at Hssc
  icases Hssc with ⟨-, #Hdir, -, -⟩
  iunfold snapDirAddr at Hdir
  try wp_auto
  wp_apply wp_ReadDir d slice.nil [] [] (DFrac.own 1) R j dq qc (.only [b]) (DFrac.own q) h rfl $$ [Hp Hcp Hn]
    as %r %err ⟨Hp, Hcp, Hn, -, Hr⟩
  · isplitl []
    · iexact Hinv
    isplitl []
    · iexact Hsh
    isplitl []
    · iPkgInit
    iframe
    isplitl []
    · iapply ownSlice_nil
    try simp only [BigSepL.bigSepL_nil]
    iempintro
  icases Hr with (⟨%names, %rs, %hr, -⟩ | ⟨%hr, -⟩)
  rotate_left
  · exact absurd ⟨hned, hfd, hnei⟩ hr.2
  obtain ⟨rfl, -⟩ := hr
  try wp_auto
  wp_apply wp_dbFilePath ss d id hcl hlen $$ [$Hpkg $Hss]
  try wp_auto
  rw [hpath]
  -- the file is there, so the stat, which cannot fail, finds it
  have hstat : {{ Fs.osInv (GF := GF) ∗ Fs.osSharedInv R ∗ Fs.osPathS R d dq j ∗
        Fs.osNames j (.only [b]) (DFrac.own q) h ∗ Fs.osCallPerm (Fs.callKey R d) qc }}
      (App (Val (@! _root_.Perennial.os.Stat)) (Val #(Fs.child d b)))
      {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); Fs.osPathS R d dq j ∗
        Fs.osNames j (.only [b]) (DFrac.own q) h ∗ Fs.osCallPerm (Fs.callKey R d) qc ∗ ⌜err = interface.nil⌝ }} := by
    iintro %Ψ Hpre HΨ
    iapply (os.Stat.wp_proofFileAnySW d b R j i (.only [b]) dq (DFrac.own q) h qc hb (by simp [Fs.NameSet.Mem]) hi) $$ Hpre
    inext
    iintro %fi %err ⟨Hp, Hn, Hcp, Hr⟩
    iapply HΨ
    iframe Hp Hn Hcp
    icases Hr with (⟨%fs, %sz, %he, -⟩ | %he)
    · ipureintro; exact he.1
    · exact absurd hnef he.2
  wp_apply wp_Exist (Fs.child d b) _ _ hstat $$ [Hp Hcp Hn] as %ex ⟨%err, %hex, Hp, Hn, Hcp, %he⟩
  · iframe; isplitl [] <;> iassumption
  subst he
  subst hex
  try wp_auto
  iapply HΦ
  isplitl
  · iunfold nameAtFQH
    iexists R, d, dq, qc
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro; exact ⟨rfl, hb, hi, by rw [← hpath]; exact hfit⟩
  · ileft; ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
