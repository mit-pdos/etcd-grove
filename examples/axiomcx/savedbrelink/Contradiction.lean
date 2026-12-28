/-
**`snap.Snapshotter.SaveDBFrom.implOk` refutes a second save of a taken index** (found 2026-12-28; not built).
Save index `i`, take its file from the directory (`snapDir_take`), rename it onto the backend's path as
`OpenSnapshotBackend` does, save `i` again, and `os.Stat` the index's path: from the axiom, `os.Stat` always
fails. In Go the second save links a new file there and `os.Stat` succeeds (`savedbrelink_test.go`).

`snapDirBody` keeps no claim on the name of an index saved and gone, so after the take the claim is the taker's
alone; the rename hands it back free (`fileFreeQ`), and nothing makes the second save take it. The file is opened
with `import all SnapHeld`, as `OpenSnapshotBackend`'s own proof opens it: the seal hides the definition, it is
not a premise of the axiom.

This is over the texts until 2026-12-28 (last at `ee6b2a7e5ec`), and compiles only there. Over the repaired ones (`rafthttp/SnapSlot.lean`)
the argument stops: no claim on the name is left for the last `os.Stat` (`../snaprepair/Checks.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.os.Rename
public import Proof.os.StatS
import all Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic snap storage backend

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [_root_.Perennial.os.Assumptions]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- What a call `ss.SaveDBFrom(rd, i)` needs of its reader and stream. -/
def saveArgs (rd : GoInterface) (i : w64) (img : w64 → backend.Data → IProp GF) : IProp GF :=
  iprop(∃ (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop) (e : GoInterface) (r0 : List w8) (D : backend.Data)
    (T : Nat), ⌜∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧ backend.boltImageLe t T⌝ ∗
    http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img i D ∗ ⧖ T ∗
    ⌜http.copyReadsOnly (GF := GF) rd⌝)

/-- The four calls one after another, each `WP` in the postcondition of the one before; the program stops if the
first save fails, and claims the last `os.Stat` fails. -/
theorem saved_again_never_a_file (ss : Loc) (dd : GoString) (rd rd' : GoInterface) (i : w64) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (R : IProp GF) (γo : VDB) (J : Fs.Ino) :
    isSnapshotter (GF := GF) ss (config.snapDirOf dd) ∗ snapDirInvG (config.snapDirOf dd) γd γh img Rm ∗
      snapDirShare γh q ∗ saveArgs rd i img ∗ saveArgs rd' i img ∗ £ 1 ∗
      R ∗ (R -∗ Rm i -∗ False) ∗ (R ==∗ □ Rm i) ∗ bPathQ γo (config.backendPathOf dd) 1 J ⊢
    WP (App (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"SaveDBFrom")) (Val #rd)) (Val #i)) {{ fun v => iprop(∃ (n : w64) (err : GoInterface),
      ⌜v = PairV #n #err⌝ ∗ (⌜err = GoInterface.nil⌝ -∗
      WP (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #(snapDBPath (config.snapDirOf dd) i)))
          (Val #(config.backendPathOf dd))) {{ fun _ =>
        WP (App (App (Val (ss @!! go.GoType.PointerType
            _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
            go!"SaveDBFrom")) (Val #rd')) (Val #i)) {{ fun _ =>
          WP (App (Val (@! _root_.Perennial.os.Stat)) (Val #(snapDBPath (config.snapDirOf dd) i))) {{ fun w =>
            iprop(∃ (fi err : GoInterface), ⌜w = PairV #fi #err ∧ err ≠ GoInterface.nil⌝) }} }} }})) }} := by
  iintro ⟨#Hss, #Hinv, Hsh, Ha1, Ha2, Hlc, HR, Hno, Hup, Hpo⟩
  iunfold saveArgs at Ha1
  iunfold saveArgs at Ha2
  icases Ha1 with ⟨%S1, %P1, %F1, %e1, %r1, %D1, %T1, %hT1, Hrd1, He1, Hs1, #Hi1, Ht1, %hc1⟩
  icases Ha2 with ⟨%S2, %P2, %F2, %e2, %r2, %D2, %T2, %hT2, Hrd2, He2, Hs2, #Hi2, Ht2, %hc2⟩
  wp_apply (snap.Snapshotter.SaveDBFrom.wp_proof ss _ rd S1 P1 F1 e1 r1 i D1 γd γh q img Rm T1 hT1)
    $$ [$Hss $Hinv $Hsh $Hrd1 $He1 $Hs1 $Hi1 $Ht1] as %n %err ⟨-, Hsh, %t, -, Hsv⟩
  · ipureintro; exact hc1
  iexists n, err
  isplitr
  · ipureintro; rfl
  iintro %he
  ihave ⟨-, #Hsv⟩ := Hsv $$ %he
  ihave #HinvB : snapDirInvB (config.snapDirOf dd) γd img Rm $$ []
  · iunfold snapDirInvG at Hinv
    icases Hinv with ⟨%γk, %γl, #Hi, -⟩
    iunfold snapDirInvB
    iexists γk, γl, γh
    iexact Hi
  -- the take
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod (snapDir_take (config.snapDirOf dd) γd img Rm i R iprop(True)) $$ Hlc HinvB Hsv HR Hno [Hup] Hnc
    with ⟨Hnc, %D, Hheld, -⟩
  · iintro HR
    imod Hup $$ HR with #H
    imodintro
    iframe H
  imodintro
  iframe Hnc
  -- the file and its name's claim, as `OpenSnapshotBackend` renames them
  ihave Hf : fileAtQ (snapDBPath (config.snapDirOf dd) i) 1 (fun i => onFs (bbolt.fileHoldsMDurS i D)) $$ [Hheld]
  · unfold snapHeld backend.fileAtDurS fileAtQ
    rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
    · simp only [onFs_none hfs]
      icases Hheld with ⟨H, -⟩; iexfalso; iexact H
    · letI := S; letI := ok; letI := has
      simp only [onFs_some hfs]
      icases Hheld with ⟨Hf, -⟩
      icases fileAtCrashFS_split _ D durNamed $$ Hf with ⟨%js, %b, %h, %is, Hn, -, Hf⟩
      iexists is
      iframe Hf
      iunfold nameAtFQH at Hn
      icases Hn with ⟨%Rt, %d, %dq, %qc, %hp, #Hos, #Hsi, Hp, Hcp, Hn⟩
      iunfold nameAtFQ
      iexists Rt, d, b, dq, js, qc, h
      iframe Hos Hsi Hp Hcp Hn
      ipureintro; exact hp
  wp_apply (os.Rename.wp_proof _ _ (fun i => onFs (bbolt.fileHoldsMDurS i D)) γo 1 1 none none J
      (fun i => onFs (bbolt.fileHoldsMDurS i D)) (snapDBPath_parent dd i) (snapDBPath_ne_backendPath dd i) rfl rfl)
    $$ [$Hf $Hpo] as %err1 ⟨-, %is, -, Hfree, -⟩
  · iapply renStep_plain
  -- the second save, which says nothing of the name's claim
  wp_apply (snap.Snapshotter.SaveDBFrom.wp_proof ss _ rd' S2 P2 F2 e2 r2 i D2 γd γh q img Rm T2 hT2)
    $$ [$Hss $Hinv $Hsh $Hrd2 $He2 $Hs2 $Hi2 $Ht2] as %n2 %err2 -
  · ipureintro; exact hc2
  unfold fileFreeQ
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iexfalso; iexact Hfree
  letI := S; letI := ok; letI := has
  simp only [onFs_some hfs]
  iunfold fileFreeFQ at Hfree
  icases Hfree with ⟨%Rt, %d, %b, %dq, %j, %qc, %h, %hp, #Hos, #Hsi, Hp, Hcp, Hn⟩
  rw [hp.1]
  wp_apply (os.Stat.wp_proofAbsentS d b Rt j (.only [b]) dq _ h qc hp.2.1 (by simp [Fs.NameSet.Mem]) hp.2.2.1)
    $$ [$Hos $Hsi $Hp $Hn $Hcp] as %fi %err3 ⟨-, -, -, %hne⟩
  iexists fi, err3
  ipureintro
  exact ⟨rfl, hne⟩

#print axioms saved_again_never_a_file

end EtcdGrove
end Perennial
