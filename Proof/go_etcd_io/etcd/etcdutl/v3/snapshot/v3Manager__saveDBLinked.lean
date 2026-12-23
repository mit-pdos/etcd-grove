/- Restore a copied one-voter database. The successful return follows the
deferred backend Close, which joins the pathname to the edited image. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.OfflineOpenLinked

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__copyAndVerifyDBLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimStoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimCloseLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.CopiedDB
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewDefaultBackendLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.etcdutl.v3.snapshot

set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

theorem v3Manager.saveDB.wp_withDirectory
    (s lg : Loc) (d b parent name : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (ht : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hsnap : (child parent name).length < 2 ^ 60)
    (htouch : PathFits (child (child parent name) go!".touch"))
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
            go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
          hashState h [] ∗ hashWrite h hashState ∗ hashSum h hashState digest }})
    (size id : w64) (v : GoString) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = [])
    (P : IProp GF) (Q : Ino → IProp GF)
    (hcreate : createSpec lg R d parent name qc P Q) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     P }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
        ⌜filepath.CleanAbs (child parent name)⌝ ∗
        s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗
        s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
        s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
        threadTok ∗ ∃ jp : Ino, Q jp ∗ ∃ a : Qp, osPathS R parent (.own a) jp ∗ osCallPerm (callKey R parent) 1 ∗
          loanFile R parent (child (child parent name) go!"db") (D.insert mvcc.membersBI.name ∅)) }} := by
  wp_start as ⟨Hlog, Hpath, Hsnap, Hskip, Hsize, %hoff, Htok, #Hlg, #Hi, #Hsi, #Ha, HT, Hd, Hc, Hn, Hm, Hb, HP⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (v3Manager.copyAndVerifyDB.wp_withDirectory walfs.filepath.wp_Join
    s lg d b parent name R j i qd qc ht m file hb hi hlen hne hdb hsnap
    htouch D T digest him hashState hcmp hNew P Q hcreate)
    $$ [$Hpkg $Hlog $Hpath $Hsnap $Hskip $Hlg $Hi $Hsi $Ha $HT $Hd $Hc $Hn $Hm $Hb $HP]
    as %err Hcopy
  icases Hcopy with (%herr | ⟨%he, Hlog, Hpath, Hsnap, Hskip, %hc, %jp, HQ, %a, Hp, Hpc, Hdb⟩)
  · cases err
    rotate_left
    · exact absurd rfl herr
    wp_auto
    iapply HΦ
    ileft; ipureintro; exact herr
  subst err
  wp_auto
  wp_apply v3Manager.outDbPath.wp_proof walfs.filepath.wp_Join s (child parent name) hc hsnap
    $$ [$Hpkg $Hsnap] as Hsnap
  ihave #Hbackend : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschema : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  wp_apply backend.WithMmapSize.wp_proof size $$ Hbackend as %opt #Hopt
  try wp_auto
  wp_apply wp_slice_literal (V := GoFunc) [opt]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (backend.NewDefaultBackend.wp_withFile
    (fun p D => iprop(loanFile R parent p D ∗ osCallPerm (callKey R parent) 1))
    (fun γ p => iprop(loanBPath R parent γ p ∗ osCallPerm (callKey R parent) 1))
    (fun cfg P D W Pk K => backend.newBackend.wp_offline cfg P D W Pk K R parent 1 hne)
    lg (child (child parent name) go!"db")
    _ (.own 1) opt size trimP D trimUnit trimUnit bFresh) $$ [Hsl Hdb Hpc Htok] as %result ⟨-, Hnew⟩
  · iframe Hsl Hopt Hdb Hpc Htok
    isplitr
    · iunfold zapLoggerOrNil; iright; iexact Hlg
    isplitr
    · ipureintro; exact ⟨BParams.WfAt_of trimP_wf rfl, rfl, hsize⟩
    isplitr
    · ipureintro; exact hoff
    iapply trim_fresh
  icases Hnew with (⟨%be, %γ, %heq, Hnew, -, -, ⟨Hbp, Hpc⟩, Htok⟩ | %hbad)
  rotate_left
  · exact absurd (show dbOpenOk from trivial) hbad.1
  subst result
  icases trim_open γ be D $$ Hnew with ⟨#HB, #HBS, #Hstop, Ho, Hwb, -, Hrb, -⟩
  wp_auto
  wp_apply schema.NewMembershipBackend.wp_proof lg _ $$ Hschema as %mb ⟨#Hmlg, #Hmbe⟩
  try wp_auto
  wp_apply (wp_trimStore γ be mb lg D id v hmem hrem)
    $$ [$Hschema $Hmbe $Hmlg $Hlg $HB $Ho $Hwb $Hrb] as ⟨Ho, Hrb⟩
  wp_apply (wp_trimCloseWith γ be (D.insert go!"members" ∅) trimP (fun _ => rfl)
    _ _ (loanBPath_join R parent γ.db (child (child parent name) go!"db") (D.insert go!"members" ∅) hne)) $$ [$Hbackend $HBS $Hstop $Ho $Hrb $Hbp] as Hclosed
  iapply HΦ
  iright
  isimp only [mvcc.membersBI]
  iframe Htok Hlog Hsnap Hsize Hskip Hpath
  isplitr
  · ipureintro; exact hc
  iexists jp
  iframe HQ
  iexists a
  iframe Hp Hpc Hclosed

theorem v3Manager.saveDB.wp_keepParent
    (s lg : Loc) (d b parent name : GoString) (R : Roots) (j i jp : Ino) (qd qc qp : Qp)
    (ht hp : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hname : NameOk name) (hsnap : (child parent name).length < 2 ^ 60) (hfresh : hp.cur !! name = none)
    (hparent : PathFits parent) (hd : PathFits (child parent name))
    (htouch : PathFits (child (child parent name) go!".touch"))
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
            go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
          hashState h [] ∗ hashWrite h hashState ∗ hashSum h hashState digest }})
    (size id : w64) (v : GoString) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
     osNames jp (.only [name]) (DFrac.own 1) hp }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
        ⌜filepath.CleanAbs (child parent name)⌝ ∗
        s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗
        s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
        s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
        threadTok ∗ ∃ a : Qp, osPathS R parent (.own a) jp ∗ osCallPerm (callKey R parent) 1 ∗
          loanFile R parent (child (child parent name) go!"db") (D.insert mvcc.membersBI.name ∅)) }} := by
  iintro %Φ H HΦ
  wp_apply (v3Manager.saveDB.wp_withDirectory s lg d b parent name R j i qd qc ht m file
    hb hi hlen hne hdb hsnap htouch D T digest him hashState hcmp hNew size id v hsize hmem hrem _ _
    (createPrepared walfs.fileutil.wp_CreateDirAllNE lg d parent name R jp qc qp hp hne hname
      hsnap hfresh hparent hd htouch)) $$ H as %err Hres
  iapply HΦ
  icases Hres with (Hbad | ⟨%he, %hc, Hlog, Hsnap, Hsize, Hskip, Hsrc, Htok, %k, %hk, Hrest⟩)
  · ileft; iexact Hbad
  subst k
  iright
  isimp only [mvcc.membersBI]
  iframe %he %hc Hlog Hsnap Hsize Hskip Hsrc Htok Hrest

theorem v3Manager.saveDB.wp_proof
    (s lg : Loc) (d b parent name : GoString) (R : Roots) (j i jp : Ino) (qd qc qp : Qp)
    (ht hp : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hname : NameOk name) (hsnap : (child parent name).length < 2 ^ 60) (hfresh : hp.cur !! name = none)
    (hparent : PathFits parent) (hd : PathFits (child parent name))
    (htouch : PathFits (child (child parent name) go!".touch"))
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
            go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
          hashState h [] ∗ hashWrite h hashState ∗ hashSum h hashState digest }})
    (size id : w64) (v : GoString) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = []) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
     osNames jp (.only [name]) (DFrac.own 1) hp }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
        ⌜filepath.CleanAbs (child parent name)⌝ ∗
        s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗
        s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
        s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
        fileHolds (child (child parent name) go!"db") (D.insert mvcc.membersBI.name ∅) ∗ threadTok) }} := by
  iintro %Φ H HΦ
  wp_apply (v3Manager.saveDB.wp_keepParent s lg d b parent name R j i jp qd qc qp ht hp m file
    hb hi hlen hne hdb hname hsnap hfresh hparent hd htouch D T digest him hashState hcmp hNew
    size id v hsize hmem hrem) $$ H as %err Hres
  iapply HΦ
  icases Hres with (Hbad | ⟨%he, %hc, Hlog, Hsnap, Hsize, Hskip, Hsrc, Htok, %a, -, Hperm, Hfile⟩)
  · ileft; iexact Hbad
  iright
  iframe Hlog Hsnap Hsize Hskip Hsrc Htok
  iframe %he %hc
  isimp only [mvcc.membersBI]
  iapply loanFile_fileHolds R parent _ _ 1 hne $$ [$Hfile $Hperm]

end Perennial.EtcdGrove.restore
