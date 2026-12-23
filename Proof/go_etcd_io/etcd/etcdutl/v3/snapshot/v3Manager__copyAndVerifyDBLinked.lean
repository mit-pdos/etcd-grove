/- Copy a complete saved image into a new restore directory with the
integrity check enabled. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.OfflineFile
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.CopiedDB
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__outDbPath
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.hasChecksum
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRewindLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTruncateLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotSourceLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SnapshotCompareLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotDestinationLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCloseLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRenameLinked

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

section copy
variable
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_CreateDirAll : fileutil.CreateDirAll.specNE (GF := GF) (hG := hG))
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

/-- Directory creation happens after the source descriptor is open.
It can reuse the source call permission and discover a new parent inode.
Q keeps the sibling names tied to that inode across the database copy. -/
def createSpec (lg : Loc) (R : Roots) (d parent name : GoString) (qc : Qp)
    (P : IProp GF) (Q : Ino → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
     osCallPerm (callKey R d) qc ∗ P }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg))
      (Val #(child parent name)))
  {{ RET #interface.nil; ∃ (jp : Ino) (qp : Qp), restoreDirReady R jp parent name qp ∗ Q jp }}

section create
variable (P : IProp GF) (Q : Ino → IProp GF)
  (hcreate : createSpec lg R d parent name qc P Q)
include wp_Join hb hi hlen hne hdb hsnap him hcmp hNew hcreate

private theorem v3Manager.copyAndVerifyDB.wp_proofPaths :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     P }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"copyAndVerifyDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
       s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
       s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
       osInv ∗ osSharedInv R ∗ ∃ (jp : Ino), Q jp ∗ ∃ (dir ino : Ino) (e a : Qp) (dd : NamesH),
       osPathS R parent (DFrac.own a) jp ∗ osCallPerm (callKey R parent) 1 ∗
       osPathS R (child parent name) (DFrac.own e) dir ∗
       osNames dir (.only [go!"db"]) (DFrac.own 1) dd ∗
       ⌜dd.cur !! go!"db" = some (.file ino)⌝ ∗ bbolt.fileHoldsM ino D) }} := by
  wp_start as ⟨Hlog, Hpath, Hsnap, Hskip, #Hlg, #Hi, #Hsi, #Ha, HT, Hd, Hc, Hn, Hm, Hb, HP⟩
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_reopen_snapshot d b R j i qd qc ht m file hb hi hlen hne.on hdb
    $$ [$Hos $Hi $Hsi $Hd $Hc $Hn $Hm $Hb] as %src ⟨Hd, Hc, Hn, Hm, Hb, %sf, %hf, Hsrc, Hso, Hsf⟩
  try wp_auto
  have he : (file.map durB).map Prod.fst = file := by simp [List.map_map, Function.comp_def]
  wp_apply (him.wp_seekReadRewind src sf (child d b) (openFd i flRO) (W64 0) (DFrac.own 1)
    (DFrac.own 1) m.synced (file.map durB) hf.1 rfl
    (by rw [List.length_map, hf.2]) he) $$ [Hsrc Hso Hsf Hm Hb] as %off %err Hres
  · iframe; iframe #
  icases Hres with (Hfail | ⟨%hs, Hmake⟩)
  rotate_left
  obtain ⟨rfl, ho⟩ := hs
  try wp_auto
  wp_apply Hmake as %sl Hread
  try wp_auto
  iunfold readSourceAt at Hread
  wp_apply Hread as %n %er ⟨Hsf, Hm, Hb, Hresult⟩
  iunfold sourceReadResult at Hresult
  icases Hresult with ⟨-, %k, %hk, Hsl, (Hrerr | ⟨%hr, Hrewind⟩)⟩
  rotate_left
  obtain ⟨rfl, hkpos⟩ := hr
  try wp_auto
  wp_apply Hrewind as ⟨Hsrc, Hso⟩
  try wp_auto
  unfold createSpec at hcreate
  wp_apply hcreate $$ [HP Hc] as ⟨%jp, %qp, Hdir, HQ⟩
  · iframe Hlg Hi Hsi Ha Hc HP
  iunfold restoreDirReady at Hdir
  icases Hdir with ⟨%dir, %hpar, %hdir, %hx, %e, %a, %b', %stamp, %hdirOk, -, Hparent, -, -, Hdir, Hcall, Hempty⟩
  try wp_auto
  icases osPathS_cleanAbs_keep R _ _ dir $$ Hdir with ⟨Hdir, %hc⟩
  wp_apply v3Manager.outDbPath.wp_proof wp_Join s (child parent name) hc hsnap $$ [$Hpkg $Hsnap] as Hsnap
  try wp_auto
  rw [show W64 2 ||| W64 64 = W64 66 by decide]
  wp_apply wp_openRestoreDB (child parent name) R dir (DFrac.own e) hdir hdirOk.2.2.2.2.1
    $$ [$Hos $Hi $Hsi $Hdir $Hcall $Hempty] as %db %dberr ⟨Hdir, Hcall, Hdb⟩
  iunfold restoreDBOpened at Hdb
  icases Hdb with (Hbad | ⟨%fd, %ino, %dd, %hdbok, Hdd, Hdb, Hdo, Hfd, Htr⟩)
  rotate_left
  obtain ⟨rfl, hfd, hnameok⟩ := hdbok
  try wp_auto
  wp_apply (him.wp_copySeekTruncate db fd (child (child parent name) go!"db") ⟨ino,true,true,none,none⟩
    src sf (child d b) (openFd i flRO) (DFrac.own 1) (DFrac.own 1) m.synced (file.map durB)
    rfl rfl hfd hf.1 (by rw [List.length_map, hf.2]) he)
    $$ [Hdb Hfd Hdo Htr Hsrc Hsf Hso Hm Hb]
    as %nc %ec ⟨Hsrc, Hsf, Hm, Hb, %od, %o, Hso, (Hcopybad | ⟨%hcopied, Hseek⟩)⟩
  · iframe; iframe #
  rotate_left
  obtain ⟨rfl, hod, ho'⟩ := hcopied
  try wp_auto
  wp_apply Hseek as %endOff %serr Hseeked
  iunfold seekImageResult at Hseeked
  icases Hseeked with (Hseekbad | ⟨%hend, Hdo, Htrunc⟩)
  rotate_left
  obtain ⟨rfl, hend, hrem⟩ := hend
  try wp_auto
  wp_apply hasChecksum.wp_proof endOff $$ [$Hpkg]
  rw [decide_eq_true hrem]
  try wp_auto
  iunfold truncateImageAt at Htrunc
  wp_apply Htrunc as %terr ⟨Hdb, Hfd, -, (%htrbad | ⟨%htr, Himage⟩)⟩
  rotate_left
  subst terr
  try wp_auto
  wp_apply (him.wp_rewindHashSum db fd (child (child parent name) go!"db")
    ⟨ino,true,true,none,none⟩ endOff hfd rfl) $$ [$Hi $Hos $Hdb $Hfd $Hdo $Himage $HT] as Hcopy
  try wp_auto
  wp_apply hNew as %hi ⟨%hty, Hhash, Hwrite, Hsum⟩
  try wp_auto
  ispecialize Hcopy $$ %hi %hashState
  wp_apply Hcopy $$ %_ %hty.1 %hty.2 Hwrite Hsum Hhash as %nh %eh ⟨Hdb, Hfd, Hdo, -, Hresult⟩
  iunfold hashImageResult at Hresult
  icases Hresult with (Hhashbad | ⟨%hh, Hsum⟩)
  rotate_left
  obtain ⟨rfl, hnh⟩ := hh
  try wp_auto
  wp_apply Hsum as %dbsha ⟨Hdbsha, -, Hfile⟩
  try wp_auto
  have hsha : (file.drop (file.length - 32)).length = 32 := by
    have := him.hasChecksum
    rw [List.length_drop]; omega
  wp_apply (wp_compare hcmp sl dbsha _ _ (DFrac.own 1) (him.trailerBuffer_length k) hsha)
    $$ [$Hsl $Hdbsha] as %same ⟨#Hsl, #Hdbsha⟩
  cases same
  · try wp_auto
    wp_apply wp_slice_literal (V := GoInterface) [byteArg sl, byteArg dbsha]
    isplitr
    · ipureintro; rfl
    iintro %args ⟨Hargs, -⟩
    try wp_auto
    wp_apply (wp_mismatch _ sl dbsha _ _ .discard .discard) $$ [Hargs] as %e ⟨%hem, -⟩
    · iframe Hargs Hsl Hdbsha
    try wp_auto
    wp_apply wp_closeRestoreFile db fd (child (child parent name) go!"db") ino true nh
      $$ [$Hi $Hdb $Hfd $Hdo] as %ignored -
    try wp_auto
    wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored' -
    · iapply lockToks_unlocked <;> rfl
    try wp_auto
    iapply HΦ
    ileft
    ipureintro; exact hem
  try wp_auto
  wp_apply wp_closeRestoreFile db fd (child (child parent name) go!"db") ino true nh
    $$ [$Hi $Hdb $Hfd $Hdo] as %ignored -
  try wp_auto
  wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored' -
  · iapply lockToks_unlocked <;> rfl
  try wp_auto
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iframe Hlog Hpath Hsnap Hskip
  -- The child and its parent use the same root key. Return the whole call
  -- permission here so the caller can decide how much to lend the backend.
  icases osCallPerm_unchild R parent name _ jp 1 $$ Hparent Hcall with ⟨Hparent, Hcall⟩
  iframe Hi Hsi
  iexists jp
  iframe HQ
  iexists dir, ino, e, a, dd
  iframe Hparent Hcall Hdir Hdd Hfile
  ipureintro; exact hnameok
  all_goals
    first
    | icases Hhashbad with ⟨%herr, -⟩
    | have herr := htrbad
    | icases Hseekbad with ⟨%herr, -, Hdb, Hdo, Hfd, -⟩
    | icases Hcopybad with ⟨%herr, Hdb, Hfd, Hdo, -⟩
    | icases Hbad with ⟨%herr, -⟩
      have herr := herr.1
    | icases Hrerr with ⟨%herr, Hsrc, Hso⟩
      have herr := herr.1
    | icases Hfail with ⟨%herr, -, Hsrc, Hso, Hsf, -, -⟩
  all_goals
    first
    | cases eh
    | cases terr
    | cases serr
    | cases ec
    | cases dberr
    | cases er
    | cases err
  all_goals
    first
    | exact absurd rfl herr
    | try wp_auto
  all_goals
    try
      wp_apply os.File.Close.wp_proof db fd (child (child parent name) go!"db") ⟨ino,true,true,none,none⟩
        $$ [$Hi $Hdb $Hfd] as %ignored -
      · iapply lockToks_unlocked <;> rfl
      try wp_auto
    wp_apply os.File.Close.wp_proof src sf (child d b) (openFd i flRO) $$ [$Hi $Hsrc $Hsf] as %ignored' -
    · iapply lockToks_unlocked <;> rfl
    try wp_auto
    iapply HΦ
    ileft
    ipureintro; exact herr

include htouch in
/-- Keep the parent path and its full permission available for creating
the WAL directory. The database file borrows that permission when opened. -/
theorem v3Manager.copyAndVerifyDB.wp_withDirectory :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     P }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"copyAndVerifyDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
       s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
       s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
       ⌜filepath.CleanAbs (child parent name)⌝ ∗
       ∃ jp : Ino, Q jp ∗ ∃ a : Qp, osPathS R parent (DFrac.own a) jp ∗ osCallPerm (callKey R parent) 1 ∗
         loanFile R parent (child (child parent name) go!"db") D) }} := by
  iintro %Φ Hpre HΦ
  wp_apply (v3Manager.copyAndVerifyDB.wp_proofPaths wp_Join s lg d b parent name R j i
    qd qc ht m file hb hi hlen hne hdb hsnap D T digest
    him hashState hcmp hNew P Q hcreate) $$ Hpre as %err Hpost
  iapply HΦ
  icases Hpost with (%he | ⟨%he, Hlog, Hpath, Hsnap, Hskip, #Hi, #Hsi, %jp, HQ, %dir, %ino, %e, %a, %dd,
    Hparent, Hcall, Hdir, Hdd, %hino, Hfile⟩)
  · ileft; ipureintro; exact he
  iright
  iframe Hlog Hpath Hsnap Hskip
  isplitr
  · ipureintro; exact he
  icases osPathS_cleanAbs_keep R _ _ dir $$ Hdir with ⟨Hdir, %hc⟩
  icases osPathS_callKey R parent _ jp $$ Hparent with ⟨Hparent, %hk⟩
  isplitr
  · ipureintro; exact hc
  iexists jp
  iframe HQ
  iexists a
  iframe Hparent Hcall
  iunfold loanFile
  iexists child parent name, go!"db", DFrac.own e, dir, dd
  iframe Hi Hsi Hdir Hdd
  isplitr
  · ipureintro; exact ⟨rfl, by decide, dbPathFits _ htouch, hk name⟩
  iunfold bbolt.nameHolds
  ileft
  iexists ino
  iframe Hfile
  ipureintro; exact hino


end create

include wp_CreateDirAll hname hsnap hfresh hne hparent hd htouch in
omit [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions] in
theorem createPrepared : createSpec (GF := GF) lg R d parent name qc
    (iprop(osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
       osNames jp (.only [name]) (DFrac.own 1) hp)) (fun k => iprop(⌜k = jp⌝)) := by
  unfold createSpec
  iintro %Φ ⟨#Hpkg, #Hlg, #Hi, #Hsi, #Ha, -, Hp, Hpc, Hpn⟩ HΦ
  wp_apply wp_createRestoreDirectoryNE wp_CreateDirAll lg R jp parent name qp hp hname hsnap hfresh hne hparent hd htouch
    $$ [Hp Hpc Hpn] as Hdir
  · iframe; iframe #
  iapply HΦ
  iexists jp, qp
  iframe Hdir
  ipureintro; rfl

include wp_Join wp_CreateDirAll hb hi hlen hne hdb hname hsnap hfresh hparent hd htouch him hcmp hNew

/-- Keep the parent path and its full permission available for creating
the WAL directory. The database file borrows that permission when opened. -/
theorem v3Manager.copyAndVerifyDB.wp_proofKeepParent :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
     osNames jp (.only [name]) (DFrac.own 1) hp }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"copyAndVerifyDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
       s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
       s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
       ⌜filepath.CleanAbs (child parent name)⌝ ∗
       ∃ a : Qp, osPathS R parent (DFrac.own a) jp ∗ osCallPerm (callKey R parent) 1 ∗
         loanFile R parent (child (child parent name) go!"db") D) }} := by
  iintro %Φ Hpre HΦ
  wp_apply (v3Manager.copyAndVerifyDB.wp_withDirectory wp_Join s lg d b parent name R j i
    qd qc ht m file hb hi hlen hne hdb hsnap htouch D T digest him hashState hcmp hNew _ _
    (createPrepared wp_CreateDirAll lg d parent name R jp qc qp hp hne hname hsnap hfresh hparent hd htouch)) $$ Hpre as %err Hpost
  iapply HΦ
  icases Hpost with (Hbad | ⟨%he, Hlog, Hpath, Hsnap, Hskip, %hc, %k, %hk, Hrest⟩)
  · ileft; iexact Hbad
  subst k
  iright
  iframe %he Hlog Hpath Hsnap Hskip %hc Hrest

/-- The original interface returns the call permission on the child. -/
theorem v3Manager.copyAndVerifyDB.wp_proof :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
     osNames jp (.only [name]) (DFrac.own 1) hp }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"copyAndVerifyDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
       s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
       s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
       ∃ (dir ino : Ino) (e : Qp) (dd : NamesH),
       osPathS R (child parent name) (DFrac.own e) dir ∗ osCallPerm (callKey R (child parent name)) 1 ∗
       osNames dir (.only [go!"db"]) (DFrac.own 1) dd ∗
       ⌜dd.cur !! go!"db" = some (.file ino)⌝ ∗ bbolt.fileHoldsM ino D) }} := by
  iintro %Φ Hpre HΦ
  wp_apply (v3Manager.copyAndVerifyDB.wp_proofPaths wp_Join s lg d b parent name R j i
    qd qc ht m file hb hi hlen hne hdb hsnap D T digest him hashState hcmp hNew _ _
    (createPrepared wp_CreateDirAll lg d parent name R jp qc qp hp hne hname hsnap hfresh hparent hd htouch)) $$ Hpre as %err Hpost
  iapply HΦ
  icases Hpost with (%he | ⟨%he, Hlog, Hpath, Hsnap, Hskip, #Hi, #Hsi, %k, %hk, %dir, %ino, %e, %a, %dd,
    Hparent, Hcall, Hdir, Hdd, %hino, Hfile⟩)
  · ileft; ipureintro; exact he
  iright
  iframe Hlog Hpath Hsnap Hskip
  isplitr
  · ipureintro; exact he
  subst k
  icases osCallPerm_child R parent name _ jp 1 $$ Hparent Hcall with ⟨-, Hcall⟩
  iexists dir, ino, e, dd
  iframe Hdir Hcall Hdd Hfile
  ipureintro; exact hino

end copy
end Perennial.EtcdGrove.restore
