/- The fresh destination in copyAndVerifyDB. CreateDirAll checks that
the snapshot directory is empty. OpenFile does not request O_TRUNC. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCopyLinked
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAllNE
public import Proof.os.MkdirAllParts

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [os.Assumptions]

/-- On success the new database name denotes the inode of the returned
descriptor. A failed call can still leave a directory entry. -/
def restoreDBOpened (snap : GoString) (j : Ino) (h : NamesH) (db : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err ≠ interface.nil ∧ db = null⌝ ∗ fmtErrorOkOrNil err ∗
       ∃ o, crOut j (.only [go!"db"]) go!"db" h (DFrac.own 1) o ∗ crMeta o) ∨
    (∃ (fd : w64) (i : Ino) (h' : NamesH),
      ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ h'.cur !! go!"db" = some (.file i)⌝ ∗
      osNames j (.only [go!"db"]) (DFrac.own 1) h' ∗
      os.ownFile db fd (child snap go!"db") (DFrac.own 1) ∗ os.ownOff db (W64 0) ∗
      osFd fd (DFrac.own 1) ⟨i, true, true, none, none⟩ ∗ trFile i True))

/-- The created destination supplies the writable empty file for copying,
a readable descriptor for verification and the name claim for reopening. -/
theorem wp_openRestoreDB (snap : GoString) (R : Roots) (j : Ino) (dq : DFrac)
    (h : NamesH) (hfresh : h.cur !! go!"db" = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗
        osPathS R snap dq j ∗ osCallPerm (callKey R snap) 1 ∗
        osNames j (.only [go!"db"]) (DFrac.own 1) h }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child snap go!"db"))) (Val #(W64 66)))
        (Val #(W32 0o600)))
    {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
        osPathS R snap dq j ∗ osCallPerm (callKey R snap) 1 ∗ restoreDBOpened snap j h db err }} := by
  iintro %Φ ⟨#Hos, #Hinv, #Hsi, Hp, Hperm, Hn⟩ HΦ
  wp_apply wp_openFreshImage snap go!"db" R j dq 1 h (by decide) hfresh
    $$ [Hp Hperm Hn] as %db %err ⟨Hp, Hperm, %o, Hout, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hp Hperm
  iunfold restoreDBOpened
  icases Hr with (⟨%he, Herr, Hm⟩ | ⟨%fd, %i, %hr, Hf, Ho, Hfd, Htr⟩)
  · ileft
    iframe %he Herr
    iexists o
    iframe Hout Hm
  iright
  obtain ⟨he, hfd, hi⟩ := hr
  rcases o with _ | ⟨x, t, i'⟩
  · simp only [crIno, hfresh] at hi; cases hi
  simp only [crIno] at hi
  subst i'
  isimp only [crOut] at Hout
  icases Hout with ⟨-, -, Hn⟩
  iexists fd, i, _
  iframe Hf Ho Hfd Htr Hn
  ipureintro
  exact ⟨he, hfd, GMap.lookup_insert _ _ _⟩

/-- filepath.Join(s.snapDir, "db") produces the same path as the file
system's child operation. OpenFile can use that exact return value. -/
theorem wp_joinOpenRestoreDB [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
    [_root_.Perennial.path.filepath.Assumptions]
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (snap : GoString) (R : Roots) (j : Ino) (dq : DFrac)
    (h : NamesH) (sl : GoSlice) (hlen : snap.length < 2 ^ 60) (hfresh : h.cur !! go!"db" = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.path.filepath ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
        osInv (GF := GF) ∗ osSharedInv R ∗ sl ↦* [snap, go!"db"] ∗ osPathS R snap dq j ∗
        osCallPerm (callKey R snap) 1 ∗ osNames j (.only [go!"db"]) (DFrac.own 1) h }}
      (App (Val (@! _root_.Perennial.path.filepath.Join)) (Val #sl))
    {{ (path : GoString), RET #path; ⌜path = child snap go!"db"⌝ ∗ sl ↦* [snap, go!"db"] ∗
        ∀ Φ : val → IProp GF,
          ▷ (∀ (db : Loc) (err : GoInterface), osPathS R snap dq j ∗ osCallPerm (callKey R snap) 1 ∗
              restoreDBOpened snap j h db err -∗ Φ (PairV #db #err)) -∗
          WP (App (App (App (Val (@! os.OpenFile)) (Val #path)) (Val #(W64 66))) (Val #(W32 0o600)))
            {{ Φ }} }} := by
  iintro %Ψ ⟨#Hfp, #Hos, #Hinv, #Hsi, Hsl, Hp, Hperm, Hn⟩ HΨ
  icases osPathS_cleanAbs_keep R snap dq j $$ Hp with ⟨Hp, %hc⟩
  wp_apply wp_Join sl [snap, go!"db"] (DFrac.own 1)
    (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hfp $Hsl] as %path ⟨%hp, Hsl⟩
  rw [join_child hc (by decide : NameOk go!"db")] at hp
  subst path
  iapply HΨ
  iframe Hsl
  isplitr
  · ipureintro; rfl
  iintro %Φ HΦ
  iapply (wp_openRestoreDB snap R j dq h hfresh) $$ [Hp Hperm Hn] HΦ
  iframe; iframe #

/-- Permissions retained for the parent and the new directory, with
the missing database name separated from all other names. -/
def restoreDirReady (R : Roots) (jp : Ino) (parent name : GoString) (qp : Qp) : IProp GF :=
  iprop(∃ (j : Ino) (hp hd hx : NamesH) (e a b : Qp) (n : Nat),
    ⌜e + a = qp ∧ e + b = 1 ∧ hp.cur !! name = some (.dir j) ∧
      hp.next ≤ n ∧ hd.cur !! go!"db" = none ∧ hx.cur = ∅⌝ ∗
    osCommitLb n ∗ osPathS R parent (DFrac.own a) jp ∗ osNames jp (.only [name]) (DFrac.own b) hp ∗
    osNames j (.except [go!"db"]) (DFrac.own 1) hx ∗
    osPathS R (child parent name) (DFrac.own e) j ∗
    osCallPerm (callKey R (child parent name)) 1 ∗
    osNames j (.only [go!"db"]) (DFrac.own 1) hd)

omit [os.Assumptions] sem in
private theorem restoreDirReady_of_empty (R : Roots) (jp : Ino) (parent name : GoString) (qp : Qp)
    (hname : NameOk name) :
    osSharedInv (GF := GF) R ∗ osPathS R parent (DFrac.own qp) jp ∗
       osCallPerm (callKey R parent) 1 ∗
       (∃ (hp hj : NamesH) (j : Ino) (n : Nat),
         ⌜hp.cur !! name = some (.dir j) ∧ hp.next ≤ n ∧ hj.cur = ∅⌝ ∗
         osNames jp (.only [name]) (DFrac.own 1) hp ∗ osNames j (.except []) (DFrac.own 1) hj ∗
         osCommitLb n) ⊢ |={⊤}=> restoreDirReady R jp parent name qp := by
  iintro ⟨#Hsi, Hp, Hperm, %hp, %hj, %j, %n, %hd, Hn, Hj, Hlb⟩
  imod osNames_splitAt R j go!"db" hj CoPset.subseteq_top $$ Hsi Hj with ⟨Hdb, Hrest⟩
  obtain ⟨e, a, b, rfl, hq⟩ := os.qp_common qp 1
  icases osCallPerm_child R parent name _ jp 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases (osPathS_frac R parent e a jp).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join jp (.only [name]) e b hp hq).2 $$ Hn with ⟨Hne, Hnb⟩
  ihave Hsnap := osPathS_child R parent name (DFrac.own e) jp j hp hname hd.1 $$ Hpe Hne
  imodintro
  iunfold restoreDirReady
  iexists j, hp, hj.restrict j (.only [go!"db"]), hj.restrict j (.except [go!"db"]), e, a, b, n
  iframe Hlb Hpa Hnb Hrest Hsnap Hperm Hdb
  ipureintro
  refine ⟨rfl, hq, hd.1, hd.2.1, ?_, ?_⟩
  · simp only [NamesH.restrict]
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), hd.2.2]
    rfl
  · simp only [NamesH.restrict, hd.2.2]; rfl

omit [os.Assumptions] in
/-- For a fresh snap directory under an existing parent, a successful
CreateDirAll supplies the missing name, path and call permission used above.
Keep the other directory entries and the remaining share of the parent. -/
theorem wp_createRestoreDirectory
    (wp_CreateDirAll : fileutil.CreateDirAll.spec (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (jp : Ino) (parent name : GoString) (qp : Qp) (h : NamesH)
    (hname : NameOk name) (hlen : (child parent name).length < 2 ^ 60) (hfresh : h.cur !! name = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
        osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
        osNames jp (.only [name]) (DFrac.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg))
        (Val #(child parent name)))
    {{ (err : GoInterface), RET #err;
        (⌜err ≠ interface.nil⌝ ∗ osPathS R parent (DFrac.own qp) jp ∗
          osCallPerm (callKey R parent) 1 ∗ ∃ h', tmpDirH jp name h') ∨
        (⌜err = interface.nil⌝ ∗ restoreDirReady R jp parent name qp) }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩ HΦ
  iapply wp_fupd
  wp_apply wp_CreateDirAll lg R jp (child parent name) parent name qp h rfl hname hlen hfresh
    $$ [Hp Hperm Hn] as %err ⟨Hp, Hperm, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%he, Htmp⟩ | ⟨%he, Hj⟩)
  · imodintro
    iapply HΦ
    ileft
    iframe %he Hp Hperm Htmp
  imod restoreDirReady_of_empty R jp parent name qp hname $$ [$Hsi $Hp $Hperm $Hj] with Hready
  imodintro
  iapply HΦ
  iright
  iframe %he Hready

omit [os.Assumptions] in
/-- The same result under the error-free filesystem contract with paths
that fit, including the temporary probe used by TouchDirAll. -/
theorem wp_createRestoreDirectoryNE
    (wp_CreateDirAll : fileutil.CreateDirAll.specNE (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (jp : Ino) (parent name : GoString) (qp : Qp) (h : NamesH)
    (hname : NameOk name) (hlen : (child parent name).length < 2 ^ 60) (hfresh : h.cur !! name = none)
    (hne : FsNoErr) (hp : PathFits parent) (hd : PathFits (child parent name))
    (ht : PathFits (child (child parent name) go!".touch")) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
        osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
        osNames jp (.only [name]) (DFrac.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg))
        (Val #(child parent name)))
    {{ RET #interface.nil; restoreDirReady R jp parent name qp }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩ HΦ
  iapply wp_fupd
  wp_apply wp_CreateDirAll lg R jp (child parent name) parent name qp h rfl hname hlen hfresh hne hp hd ht
    $$ [Hp Hperm Hn] as ⟨Hp, Hperm, Hj⟩
  · iframe; iframe #
  imod restoreDirReady_of_empty R jp parent name qp hname $$ [$Hsi $Hp $Hperm $Hj] with Hready
  imodintro
  iapply HΦ
  iexact Hready

end Perennial.EtcdGrove.backend.SnapshotPipe
