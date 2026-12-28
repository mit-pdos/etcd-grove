/- Snapshot's successful server return and the exact end needed on the
receiving side. The transport must deliver the completion for the same
queue whose bytes reached the file. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotServiceLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCopyLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotSyncLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode EtcdPb Fs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

def completed (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) : IProp GF :=
  iprop(⌜endsInTrailer cid mid digest xs⌝ ∗
    ∃ (D : Data) (T : Nat), ⧖ T ∗ ⌜accept D T ∧ RestoreInput D T digest (payload xs)⌝)

/-- The server can close at the length of its send queue after a nil return.
The transport retains the send token and publishes the separate result. -/
theorem transferEnd.complete (sg : StreamNames) (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) :
    transferEnd (GF := GF) sg cid mid accept digest GoInterface.nil ⊢
      ∃ xs : List SnapshotRespC, srvSendTok (Rep := pbSnapshotResponseS) sg xs ∗
        completed cid mid accept digest xs := by
  unfold transferEnd completed
  iintro ⟨%xs, Htok, (⟨%hne, -⟩ | ⟨%hp, Hdata⟩)⟩
  · exact absurd rfl hne
  iexists xs
  iframe Htok Hdata
  ipureintro; exact hp.2


open go_etcd_io.etcd.cache.v3 (statusCodeIs)

/-- Only calls which actually return a value from the initialized table
need a status fact from the table. The default error has code Unknown. -/
def mappedErrorsNonzero : IProp GF :=
  iprop(□ ∀ (mp : Loc) (M : GMap GoInterface GoInterface) (k e : GoInterface),
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.toGRPCErrorMap ↦□ mp -∗
    (letI := EtcdGrove.v3rpc.errKeys; (mp ↦$□ M : IProp GF)) -∗ ⌜M !! k = some e⌝ -∗
    ∃ c : w32, ⌜c ≠ W32 0⌝ ∗ statusCodeIs e c)

theorem mappedErrorsNonzero_of_init
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      mappedErrorsNonzero := by
  iintro #Hpkg
  ihave #Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨#Hmap, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMap at Hmap
  icases Hmap with ⟨%mp, %M, %kf, %kc, %ka, #Hmp, #HM, -, -, -, -, -, -, -, #Hnz⟩
  unfold mappedErrorsNonzero
  iintro !> %p %m %k %e #Hp #Hm %hk
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hmp Hp
  subst p
  letI := EtcdGrove.v3rpc.errKeys
  ihave %heq := ownMap_agree mp _ _ M m $$ [$HM $Hm]
  subst m
  iapply Hnz $$ []
  ipureintro; exact hk

theorem failed.close (sg : StreamNames) (err : GoInterface) :
    mappedErrorsNonzero (GF := GF) ∗ failed sg err ⊢
      srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) sg [] ∨
        ∃ c : w32, ⌜c ≠ W32 0⌝ ∗ statusCodeIs err c := by
  unfold failed mappedErrorsNonzero
  iintro ⟨#Hm, (Htok | ⟨%k, (Hc | ⟨%mp, %M, #Hg, #Hmap, %hk⟩)⟩)⟩
  · ileft; iexact Htok
  · iright; iexists (W32 2); iframe Hc; ipureintro; decide
  iright
  iapply Hm $$ Hg Hmap
  ipureintro; exact hk

/-- Only normal return hands the transport a completion. The send token
stays linear, while the image and its time lower bound can be shared. -/
theorem handler_close (sg : StreamNames) (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (err : GoInterface) :
    mappedErrorsNonzero (GF := GF) ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ failed sg err) ∨
       (⌜err = GoInterface.nil⌝ ∗ transferEnd sg cid mid accept digest GoInterface.nil)) ⊢
    (⌜err ≠ GoInterface.nil⌝ ∗
      (srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) sg [] ∨
       ∃ c : w32, ⌜c ≠ W32 0⌝ ∗ statusCodeIs err c)) ∨
    (⌜err = GoInterface.nil⌝ ∗ ∃ xs : List SnapshotRespC,
       srvSendTok (Rep := pbSnapshotResponseS) sg xs ∗ □ completed cid mid accept digest xs) := by
  iintro ⟨Hm, (⟨Hne, Hfail⟩ | ⟨He, Hend⟩)⟩
  · ileft; iframe Hne
    iapply failed.close sg err $$ [$Hm $Hfail]
  iright; iframe He
  icases transferEnd.complete sg cid mid accept digest $$ Hend with ⟨%xs, Hs, Hc⟩
  iexists xs; iframe Hs
  unfold completed
  icases Hc with ⟨%ht, %D, %T, #HT, %ha⟩
  iintro !>
  isplitr
  · ipureintro; exact ht
  iexists D, T; iframe HT; ipureintro; exact ha

variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

omit [go.Semantics] in
/-- What a copied file gives the restore code when its last received
response is the one certified by the server. No assumption about the
last remaining count or checksum test is needed here. -/
theorem completed.file (i : Ino) (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) :
    completed (GF := GF) cid mid accept digest xs ∗ io.copyDst i (· = payload xs) ⊢
      ∃ (D : Data) (T : Nat) (m : OsMeta) (bs : List ByteG),
        ⧖ T ∗ osMeta i (DFrac.own 1) m ∗ osBytes i 0 (DFrac.own 1) bs ∗
        ⌜FinalCount xs ∧ accept D T ∧ io.cpOk m ∧ bs.length = m.size ∧
          bs.map (·.1) = payload xs ∧ m.size % 512 = 32 ∧
          RestoreInput D T digest (bs.map (·.1))⌝ := by
  unfold completed
  iintro ⟨⟨%ht, %D, %T, HT, %ha⟩, Hfile⟩
  ihave ⟨%m, %bs, Hm, Hb, %hb⟩ := io.copyDst_elim i (· = payload xs) $$ Hfile
  iexists D, T, m, bs
  iframe HT Hm Hb
  ipureintro
  obtain ⟨hc, hl, he⟩ := hb
  refine ⟨ht.last, ha.1, hc, hl, he, ?_, he.symm ▸ ha.2⟩
  rw [← hl, ← List.length_map (f := Prod.fst), he]
  exact ha.2.hasChecksum

variable [os.Assumptions] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- Sync preserves the accepted bytes at the file inode. It makes no claim
about the later rename, or the persistence of the directory entry. -/
theorem completed.wp_fsync (f : Loc) (fd : w64) (path : GoString) (d : OsFd)
    (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) :
  {{ osInv (GF := GF) ∗ os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
      completed cid mid accept digest xs ∗ io.copyDst d.ino (· = payload xs) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync)) (Val #f))
  {{ (err : GoInterface), RET #err;
     os.ownFile f fd path (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
     ((⌜err = interface.nil⌝ ∗ ∃ (D : Data) (T : Nat) (m : OsMeta),
       ⧖ T ∗ osMeta d.ino (DFrac.own 1) m.synced ∗
       osBytes d.ino 0 (DFrac.own 1) ((payload xs).map durB) ∗
       ⌜accept D T ∧ io.cpOk m ∧ m.size = (payload xs).length ∧
         RestoreInput D T digest (payload xs)⌝) ∨
      (⌜err ≠ interface.nil⌝ ∗ completed cid mid accept digest xs ∗
        io.copyDst d.ino (· = payload xs))) }} := by
  iintro %Φ ⟨#Hi, Hf, Hfd, Hdone, Hd⟩ HΦ
  wp_apply wp_fsync_copy f fd path d (· = payload xs)
    $$ [$Hi $Hf $Hfd $Hd] as %err ⟨Hf, Hfd, Hr⟩
  iapply HΦ
  iframe Hf Hfd
  icases Hr with (⟨%he, %m, %file, Hm, Hb, %h⟩ | ⟨%he, -, Hd⟩)
  · obtain ⟨hok, hl, rfl⟩ := h
    iunfold completed at Hdone
    icases Hdone with ⟨-, %D, %T, HT, %ha⟩
    ileft
    iframe %he
    iexists D, T, m
    iframe HT Hm Hb
    ipureintro; exact ⟨ha.1, hok, hl.symm, ha.2⟩
  · iright
    iframe %he Hdone Hd

end Perennial.EtcdGrove.backend.SnapshotPipe
