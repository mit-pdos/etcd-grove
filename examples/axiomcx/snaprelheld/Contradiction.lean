/-
**`snap.Snapshotter.ReleaseSnapDBs.implOk` refutes the removal of a taken file** (found 2026-12-28; not built).
An index `i` is saved. Take its file from the directory (`snapDir_takeQ`), release the files below a larger index, and
rename the taken file as `OpenSnapshotBackend` does. From the axiom the rename always succeeds. In Go the release
removes the file and the rename fails (`snaprelheld_test.go`).

The axiom's docstring says that no caller holds `Rm i` of a held file, since the taker's resource is sealed in the
token. But `snapDir_takeQ` makes `□ Rm i` at the take, and its `Q` lets the taker keep it. The file is opened with
`import all SnapHeld`, as `OpenSnapshotBackend`'s own proof opens it.

This is over the texts until 2026-12-28 (last at `ee6b2a7e5ec`), and compiles only there. Over the repaired ones (`rafthttp/SnapSlot.lean`)
the argument stops: `ReleaseSnapDBs`'s premise at the taken index (`../snaprepair/Checks.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.os.Rename
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseSnapDBs
import all Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic snap storage backend go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [_root_.Perennial.os.Assumptions]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- A removal fact a client can choose: every index but `i` may go, and `i` once the mark `γ` is set. -/
def rmMark (γ : GName) (i j : w64) : IProp GF := iprop(⌜j ≠ i⌝ ∨ dghostVar γ DFrac.discard true)

/-- The two calls, the rename's `WP` in the release's postcondition, on an index `i` saved before (`snapSaved`); it claims
that the rename succeeds. -/
theorem released_taken_file_renamed (ss sn mp : Loc) (dd : GoString) (i : w64) (γd γh γ : GName)
    (q : Qp) (img : w64 → backend.Data → IProp GF) (γo : VDB) (J : Fs.Ino) (dq dq' : DFrac) (md : SnapshotMetadataM) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter (GF := GF) ss (config.snapDirOf dd) ∗
      snapDirInvG (config.snapDirOf dd) γd γh img (rmMark γ i) ∗ snapDirShare γh q ∗ snapSaved γd i ∗ £ 1 ∗
      dghostVar γ (DFrac.own 1) false ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ bPathQ γo (config.backendPathOf dd) 1 J ⊢
    WP (App (Val (ss @!! go.GoType.PointerType
          _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
          go!"ReleaseSnapDBs")) (Val #sn)) {{ fun _ =>
        WP (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #(snapDBPath (config.snapDirOf dd) i)))
            (Val #(config.backendPathOf dd))) {{ fun w => iprop(⌜w = #GoInterface.nil⌝) }} }} := by
  iintro ⟨#Hpkg, #Hss, #Hinv, Hsh, #Hsv, Hlc, HR, Hsn, Hsm, Hpo⟩
  ihave #HinvB : snapDirInvB (config.snapDirOf dd) γd img (rmMark γ i) $$ []
  · iunfold snapDirInvG at Hinv
    icases Hinv with ⟨%γk, %γl, #Hi, -⟩
    iunfold snapDirInvB
    iexists γk, γl, γh
    iexact Hi
  -- the take
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod (snapDir_takeQ (config.snapDirOf dd) γd img (rmMark γ i) i (dghostVar γ (DFrac.own 1) false) iprop(True)
      iprop(□ rmMark γ i i)) $$ Hlc HinvB Hsv HR [] [] Hnc with ⟨Hnc, #Hrm, %D', Hheld, -⟩
  · iintro HR Hrm
    iunfold rmMark at Hrm
    icases Hrm with (%hne | Hm)
    · exact absurd rfl hne
    ihave %h := dghostVar_agree γ _ _ _ _ $$ HR Hm
    cases h
  · iintro HR
    imod dghostVar_update true γ false $$ HR with HR
    imod dghostVar_persist γ 1 true $$ HR with #HR
    imodintro
    iunfold rmMark
    isplitr
    · itrivial
    isplitr
    · iintro !>; iright; iexact HR
    · iintro !>; iright; iexact HR
  imodintro
  iframe Hnc
  -- the file and its name's claim, as `OpenSnapshotBackend` renames them
  ihave Hf : fileAtQ (snapDBPath (config.snapDirOf dd) i) 1 (fun i => onFs (bbolt.fileHoldsMDurS i D')) $$ [Hheld]
  · unfold snapHeld backend.fileAtDurS fileAtQ
    rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
    · simp only [onFs_none hfs]
      icases Hheld with ⟨H, -⟩; iexfalso; iexact H
    · letI := S; letI := ok; letI := has
      simp only [onFs_some hfs]
      icases Hheld with ⟨Hf, -⟩
      icases fileAtCrashFS_split _ D' durNamed $$ Hf with ⟨%js, %b, %h, %is, Hn, -, Hf⟩
      iexists is
      iframe Hf
      iunfold nameAtFQH at Hn
      icases Hn with ⟨%Rt, %d, %dq, %qc, %hp, #Hos, #Hsi, Hp, Hcp, Hn⟩
      iunfold nameAtFQ
      iexists Rt, d, b, dq, js, qc, h
      iframe Hos Hsi Hp Hcp Hn
      ipureintro; exact hp
  -- the release: it is allowed, for the taker kept `Rm i`
  wp_apply (snap.Snapshotter.ReleaseSnapDBs.wp_proof ss sn mp _ dq dq' md γd γh q img (rmMark γ i))
    $$ [$Hpkg $Hss $Hsn $Hsm $Hinv $Hsh] as %err1 -
  · iintro !> %j -
    by_cases hj : j = i
    · subst hj; iexact Hrm
    · iunfold rmMark; ileft; ipureintro; exact hj
  wp_apply (os.Rename.wp_proof _ _ (fun i => onFs (bbolt.fileHoldsMDurS i D')) γo 1 1 none none J
      (fun i => onFs (bbolt.fileHoldsMDurS i D')) (snapDBPath_parent dd i) (snapDBPath_ne_backendPath dd i) rfl rfl)
    $$ [$Hf $Hpo] as %err2 ⟨%he2, -⟩
  · iapply renStep_plain
  ipureintro
  rw [he2]

#print axioms released_taken_file_renamed

end EtcdGrove
end Perennial
