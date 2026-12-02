/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__DBFilePath.lean`
(`db.go`'s `DBFilePath` and `dbFilePath`, with their bodies; KC-12, 2026-12-02: until then the
trust-boundary axiom of D22 S-f). At the program's file-extension instances (`theFs`, which carry
`FsNoErrAll`; none: `fileAt` is `False`): `fileutil.ReadDir(s.dir)` with no error
(`fileutil.ReadDir.wp_specNE`: the directory is the file's, `osPathS`), `dbFilePath(id)` is
`filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))` = `snapDBPath sd id` (the directory clean and
absolute, `osPathS_cleanAbs_keep`; the name `snapDBName id`, `fmt.Sprintf_render_of`), and
`fileutil.Exist` of it is true (`os.Stat.wp_fileAnySW`, its error arm refuted by `FsNoErrAll`), so
the warning and `ErrNoDBSnapshot` are not reached. The error arm of the spec is never taken.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.path.filepath.Join
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirNE
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenNames
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Proof.fmt.WalName
public import Proof.os.StatNE
public import Perennial.Proof.fmt.OutLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs snap backend

/-- The pieces of `%016x.snap.db`. -/
theorem snap.encode_snapDBName :
    go!"%016x.snap.db" =
      _root_.Perennial.fmt.encode [.dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!".snap.db"] := by
  simp [_root_.Perennial.fmt.encode, _root_.Perennial.fmt.Piece.encode,
    _root_.Perennial.fmt.decimalNat_eq, _root_.Perennial.fmt.digitByte, _root_.Perennial.fmt.verb_x]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- See the file header. -/
theorem snap.Snapshotter.DBFilePath.wp_proof
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Exist : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG) := by
  intro ss sd id D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileAt, onFs_none hfs]
    iintro %Φ ⟨-, -, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.fileAt, onFs_some hfs, backend.fileAtF, backend.nameAtF]
    obtain ⟨Sio, hino, hpath, h1, h2⟩ := nex.ok
    haveI := h1; haveI := h2
    wp_start as ⟨#Hss, Hfa⟩
    icases Hfa with ⟨%i, Hna, Hf⟩
    icases Hna with ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
    obtain ⟨hpth, hb, hi, hfit⟩ := hp
    -- the file's path is `sd/<name>`: its directory is `sd`, its name `snapDBName id`
    have hb' : NameOk (snapDBName id) := snap.snapDBName_nameOk id
    obtain ⟨rfl, rfl⟩ : sd = d ∧ snapDBName id = b := by
      change child sd (snapDBName id) = child d b at hpth
      have h1 := congrArg baseOf hpth
      rw [baseOf_child' _ _ hb', baseOf_child' _ _ hb] at h1
      subst h1
      have h2 := congrArg parentOf hpth
      rw [parentOf_child' _ _ hb', parentOf_child' _ _ hb'] at h2
      exact ⟨Option.some.inj h2, rfl⟩
    icases osPathS_cleanAbs_keep R sd dq j $$ Hp with ⟨Hp, %hclean⟩
    iunfold isSnapshotter at Hss
    icases Hss with ⟨-, #Hdir, -, %lg, #Hlg, -⟩
    have hnoD : FsNoErrOn (· = sd) := ⟨Sio, hino, h1, h2, fun _ _ => hpath _⟩
    have hfitD : PathFits sd := pathFits_of_child hfit
    have hnoF : FsNoErrAt (child sd (snapDBName id)) := ⟨⟨Sio, hino, h1, h2, fun _ _ => hpath _⟩, hfit⟩
    ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    ihave #Hfp : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
    · iPkgInit
    wp_auto
    wp_apply fileutil.ReadDir.wp_specNE wp_Strings wp_Ext sd slice.nil [] [] (DFrac.own 1) R j dq qc
      (.only [snapDBName id]) (DFrac.own 1) h rfl hnoD hfitD $$ [Hp Hcp Hn]
      as %r %err ⟨Hp, Hcp, Hn, -, %names, %rs, %hr, -⟩
    · isplitl []
      · iexact Hinv
      isplitl []
      · iexact Hsh
      isplitl []
      · iexact Hfu
      iframe
      isplitl []
      · iapply ownSlice_nil
      try simp only [BigSepL.bigSepL_nil]
      iempintro
    obtain ⟨rfl, -⟩ := hr
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.uint64 #id]
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply (_root_.Perennial.fmt.Sprintf_render_of wp_Sprintf _ _ _ _
      [.int (uint.Z id)] (DFrac.own 1) snap.encode_snapDBName ?fits ?nm ?nq) $$ [Hasl]
      as %nm ⟨-, -, %hnm⟩
    case fits =>
      exact .dir _ _ _ _ _ ⟨by simp, by simp [_root_.Perennial.fmt.ZeroWidthOk]⟩
        (.lit _ _ _ (by decide) .nil)
    case nm => simp [_root_.Perennial.fmt.Arg.NoMethod]
    case nq => intro zw h; simp [_root_.Perennial.fmt.verb_x, _root_.Perennial.fmt.verb_q] at h
    · iframe
      iapply BigSepL2.bigSepL2_cons.2
      isplitr
      · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .uint64 id
      iapply BigSepL2.bigSepL2_nil.2
      itrivial
    have hname : nm = snapDBName id := by
      rw [hnm]
      simp only [_root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn,
        _root_.Perennial.fmt.verb_x, if_true, Option.getD_some, List.append_nil]
      rw [fmt.hexPad16_uint, snapDBName, WalFs.hex16_hexPad]
    subst hname
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [sd, snapDBName id]
    isplitr
    · ipureintro; rfl
    iintro %jsl ⟨Hjsl, -⟩
    have hjl : ([sd, snapDBName id].map List.length).sum + 2 ≤ _root_.Perennial.strings.joinMax := by
      have := hfit.1
      unfold _root_.Perennial.strings.joinMax
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, child, snapDBPath,
        List.length_append, List.length_cons] at this ⊢
      omega
    wp_apply wp_Join _ [sd, snapDBName id] _ hjl $$ [$Hjsl] as %fn ⟨%hfn, -⟩
    rw [WalFs.join_child hclean hb'] at hfn
    subst hfn
    try wp_auto
    wp_apply (wp_Exist (child sd (snapDBName id))
      iprop(osInv ∗ osSharedInv R ∗ osPathS R sd dq j ∗ osNames j (.only [snapDBName id]) (DFrac.own 1) h ∗
        osCallPerm (callKey R sd) qc)
      (fun err => iprop(osPathS R sd dq j ∗ osNames j (.only [snapDBName id]) (DFrac.own 1) h ∗
        osCallPerm (callKey R sd) qc ∗ ⌜err ≠ interface.nil → ¬ FsNoErrAt (child sd (snapDBName id))⌝))
      ?stat) $$ [Hp Hn Hcp] as %ex ⟨%err, %hex, Hp, Hn, Hcp, %herr⟩
    case stat =>
      iintro %Ψ HP HΨ
      wp_apply os.Stat.wp_fileAnySW sd (snapDBName id) R j i (.only [snapDBName id]) dq (DFrac.own 1) h qc
        hb' (by simp [NameSet.Mem]) hi $$ HP as %fi %err' ⟨Hp, Hn, Hcp, Hr⟩
      iapply HΨ
      iframe
      icases Hr with (⟨%fs, %sz, ⟨%he, -⟩, -⟩ | %he)
      · ipureintro; intro hne; exact absurd he hne
      · ipureintro; intro _; exact he.2
    · iframe; (repeat' isplitl []) <;> iassumption
    have he0 : err = interface.nil := by
      exact Classical.byContradiction fun hne => herr hne hnoF
    subst he0
    rw [decide_eq_true rfl] at hex
    subst hex
    wp_auto
    iapply HΦ
    isplitl [Hp Hcp Hn Hf]
    · iexists i
      iframe Hf
      iexists R, sd, snapDBName id, dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      ipureintro; exact ⟨rfl, hb', hi, hfit⟩
    ileft
    ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
