/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__DBFilePath.lean`, over `snap/db.go`'s
translation (`DBFilePath` and `dbFilePath`, with their bodies since smallax, 2026-12-10, #92; until then a
trust-boundary axiom, D22 S-f, 2026-10-19).

At the program's file-extension instances (`backend.theFs`; the claim is `False` without them), which carry
`FsNoErrAll`:
* `fileutil.ReadDir(s.dir)` succeeds: its error arm needs the file system to fail on the directory
  (`¬ (FsNoErrOn (· = sd) ∧ PathFits sd ∧ FsNoErrIno)`), which `FsNoErrAll` excludes;
* `s.dbFilePath(id)` is `snapDBPath sd id` (`DBFilePathLemmas.lean`: `fmt.Sprintf("%016x.snap.db", id)` is
  `snapDBName id`, and `filepath.Join` of the snapshot directory and that name appends it);
* `fileutil.Exist` of it answers `true` (`os.Stat.wp_fileAnySW` on the name's claim, as
  `bootstrapBackendExistNamed.wp_proof`).
So it returns the path and `nil`; the warning and `ErrNoDBSnapshot` are not reached. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.path.filepath.Join
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.DBFilePathLemmas
public import Proof.os.StatNE
public import Proof.runtime.RootClaim
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

theorem snap.Snapshotter.DBFilePath.wp_proof
    (hRD : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG))
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG) := by
  intro ss sd id q j b h i
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.onFs_none hfs]
    iintro %Φ ⟨-, -, H⟩ -
    iexfalso; iexact H
  letI := Sx; haveI := okx; haveI := hasx; haveI := nex
  simp only [backend.onFs_some hfs, backend.nameAtFQH]
  wp_start as ⟨#Hss, %R, %d, %dq, %qc, ⟨%hp, %hb, %hi, %hfit⟩, #Hinv, #Hsi, Hpath, Hperm, Hn⟩
  iunfold isSnapshotter at Hss
  icases Hss with ⟨#Hro, #Hdir, %hdd, %lg, #Hlg, #Hlgok⟩
  obtain ⟨dd, rfl⟩ := hdd
  -- the claim's directory and name are the snapshot directory and the index's name
  have hb' := snapDBName_nameOk id
  have hpd : d = config.snapDirOf dd ∧ b = snapDBName id := by
    have h1 := congrArg baseOf hp
    have h2 := congrArg parentOf hp
    rw [show snapDBPath (config.snapDirOf dd) id = child (config.snapDirOf dd) (snapDBName id) from rfl] at h1 h2
    rw [Fs.baseOf_child' _ _ hb', Fs.baseOf_child' _ _ hb] at h1
    rw [Fs.parentOf_child' _ _ hb', Fs.parentOf_child' _ _ hb] at h2
    exact ⟨(Option.some.inj h2).symm, h1.symm⟩
  obtain ⟨rfl, rfl⟩ := hpd
  have hdfit : PathFits (config.snapDirOf dd) := Fs.pathFits_of_child hfit
  ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hfp : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  (try wp_auto)
  -- `fileutil.ReadDir(s.dir)`: it succeeds
  ihave Hsl0 : slice.nil ↦*{DFrac.own 1} ([] : List GoFunc) $$ []
  · iapply ownSlice_nil
  wp_apply (hRD (config.snapDirOf dd) slice.nil [] [] (DFrac.own 1) R j dq qc (.only [snapDBName id])
      (DFrac.own q) h rfl) $$ [Hpath Hperm Hn Hsl0]
    as %r %err ⟨Hpath, Hperm, Hn, -, Hres⟩
  · iframe
    (repeat' isplitl []) <;> (first | iassumption | (iapply BigSepL.bigSepL_nil.2; iempintro))
  icases Hres with (⟨%names, %rs, ⟨%herr, -⟩, -⟩ | ⟨⟨-, %hne⟩, -⟩)
  rotate_left
  · exfalso; apply hne
    obtain ⟨Sio, hino, hpath, h1, h2⟩ := nex.ok
    exact ⟨⟨Sio, hino, h1, h2, fun p _ => hpath p⟩, hdfit, ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩⟩
  subst herr
  (try wp_auto)
  -- `s.dbFilePath(id)`
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoAny) [interface.mkOk go.uint64 #id]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply snap.wp_Sprintf_snapDBName id _ (DFrac.own 1) $$ [$Hasl] as %nm ⟨-, %hnm⟩
  subst hnm
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [config.snapDirOf dd, snapDBName id]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  have hlen : ([config.snapDirOf dd, snapDBName id].map List.length).sum + 2 ≤
      _root_.Perennial.strings.joinMax := by
    have := hfit.1
    simp only [snapDBPath, Fs.child, List.length_append, List.length_cons] at this
    unfold _root_.Perennial.strings.joinMax
    simp; omega
  wp_apply wp_Join _ [config.snapDirOf dd, snapDBName id] (DFrac.own 1) (by simpa using hlen)
    $$ [$Hjsl] as %fn ⟨%hfn, -⟩
  rw [joinModel_snapDBPath] at hfn
  subst hfn
  (try wp_auto)
  -- `fileutil.Exist(fn)`: true
  have hne : FsNoErrAt (child (config.snapDirOf dd) (snapDBName id)) := fsNoErrAt_of_all hfit
  have hStat :
      {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R (config.snapDirOf dd) dq j ∗
          osNames j (.only [snapDBName id]) (DFrac.own q) h ∗
          osCallPerm (callKey R (config.snapDirOf dd)) qc }}
        (App (Val (@! os.Stat)) (Val #(snapDBPath (config.snapDirOf dd) id)))
      {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err);
          osPathS R (config.snapDirOf dd) dq j ∗ osNames j (.only [snapDBName id]) (DFrac.own q) h ∗
          osCallPerm (callKey R (config.snapDirOf dd)) qc ∗ ⌜err = interface.nil⌝ }} := by
    iintro %Ψ Hpre HΨ
    rw [show snapDBPath (config.snapDirOf dd) id = child (config.snapDirOf dd) (snapDBName id) from rfl]
    wp_apply os.Stat.wp_fileAnySW (config.snapDirOf dd) (snapDBName id) R j i (.only [snapDBName id])
      dq (DFrac.own q) h qc hb (by simp [NameSet.Mem]) hi $$ Hpre as %fi %err ⟨Hp, Hn, Hperm, Hor⟩
    iapply HΨ
    iframe
    icases Hor with (⟨%fs, %sz, %he, -⟩ | %he)
    · ipureintro; exact he.1
    · ipureintro; exact (he.2 hne).elim
  wp_apply (hEx (snapDBPath (config.snapDirOf dd) id) _ _ hStat) $$ [Hpath Hperm Hn]
    as %x ⟨%err, %hx, Hpath, Hn, Hperm, %herr⟩
  · iframe Hpath Hperm Hn; iframe #
  rw [hx, decide_eq_true herr]
  (try wp_auto)
  iapply HΦ
  isplitl
  · iexists R, config.snapDirOf dd, dq, qc
    iframe Hpath Hperm Hn
    iframe #
    ipureintro; exact ⟨rfl, hb, hi, hfit⟩
  ileft
  ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
