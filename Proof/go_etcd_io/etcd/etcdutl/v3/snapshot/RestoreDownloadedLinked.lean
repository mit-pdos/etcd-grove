/- Restore directly from a published download whose stream carries a
completion proof. The publisher identifies the same response list for both
the durable file bytes and the accepted server image. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashFactoryLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__RestoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreSavedLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open WalFs WalEnc Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.raft.v3
open go_etcd_io.etcd.etcdutl.v3.snapshot go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option autoImplicit false
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]
open EtcdPb

/-- Select this completion when opening SaveWithVersion. -/
abbrev snapshotCompletion (cid mid : w64) (digest : List w8 → List w8) : Completion GF :=
  some (fun _ => completed cid mid validImage digest)

/-- The image, time bound and file refer to one completed download. The
caller keeps the image name across restore. Membership assumptions can
therefore concern just that database. -/
def published (b : GoString) (j : Ino) (cid mid : w64) (digest : List w8 → List w8)
    (vs : GoString) (D : Data) (T : Nat) : IProp GF :=
  iprop(∃ (γ : StreamNames) (xs : List SnapshotRespC),
    savedAt b j validImage digest vs γ xs ∗ ⧖ T ∗
    ⌜endsInTrailer cid mid digest xs ∧ validImage D T ∧ RestoreInput D T digest (payload xs)⌝)

theorem published.of_saved (b : GoString) (j : Ino) (cid mid : w64)
    (digest : List w8 → List w8) (vs : GoString) (γ : StreamNames) (xs : List SnapshotRespC) :
    savedAt (GF := GF) b j validImage digest vs γ xs (snapshotCompletion cid mid digest) ⊢
      ∃ (D : Data) (T : Nat), published b j cid mid digest vs D T := by
  iintro Hsave
  iunfold snapshotCompletion at Hsave
  ihave ⟨Hsave, #Hdone⟩ := savedAt.finish b j validImage digest vs γ xs
    (fun _ => completed cid mid validImage digest) $$ Hsave
  iunfold completed at Hdone
  icases Hdone with ⟨%ht, %D, %T, #HT, %hdata⟩
  iexists D, T
  unfold published
  iexists γ, xs
  iframe Hsave HT
  ipureintro; exact ⟨ht, hdata⟩

variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]

/-- The only snapshot-specific input is the file published by
SaveWithVersion. Replay before a first response cannot publish a file. -/
theorem v3Manager.Restore.wp_fromDownload
    (s lg : Loc) (d b root : GoString) (R : Roots) (j jr : Ino) (qd qr : Qp)
    (hr : NamesH) (hb : NameOk b)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hsnap : (child (child root go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child root go!"member"))
    (htouch : PathFits (child (child (child root go!"member") go!"snap") go!".touch"))
    (cid mid : w64) (digest : List w8 → List w8)
    (vs : GoString) (D : Data) (T : Nat)
    (hsingle : (∃ id v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)]) ∧
        bktEnts (bktOf D mvcc.membersRemovedBI.name) = [])
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : hashFactory hashState digest)
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (name url token : GoString) (peers : GoSlice)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (hempty : hr.cur = ∅) (hroot : root ≠ [])
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (hfips : crypto.fips140.GodebugFips140Off)
    (hk : callKey R d = callKey R root)
    (hwd : PathFits (child (child root go!"member") go!"wal")) (hwt : PathFits (child (child (child root go!"member") go!"wal") go!".touch"))
    (hshort : (child (child root go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child root go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child root go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child root go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child root go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) ∗ peers ↦* [url] ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
     published b j cid mid digest vs D T ∗
     osPathS R root (.own qr) jr ∗ osNames jr (.except []) (.own 1) hr }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Restore"))
      (Val #(singleConfig (child d b) root name url token peers size)))
  {{ (err : GoInterface), RET #err;
     ⌜err ≠ GoInterface.nil⌝ ∨ (∃ (jp : Ino) (id : w64),
       ⌜Restore.history (restoredData D id (singleMember name url token)) = Restore.history D ∧
         ∃ L rev u, mvcc.api.mvccImageOk D L rev u ∧
           mvcc.api.mvccImageOk (restoredData D id (singleMember name url token)) L rev u⌝ ∗
       restoreDone s lg (child (child root go!"member") go!"snap") (child (child root go!"member") go!"wal")
         (child root go!"member") go!"wal" size R jp D id
         (membership.clusterIdOf [(singleMember name url token).id]) (singleMember name url token)) }} := by
  iintro %Φ ⟨#Hpkg, Hs, Hpeers, %hoff, Htok, #Hlg, #Hi, #Hsi, #Ha, Hd, Hc, Hsave, Hr, Hrn⟩ HΦ
  iunfold published at Hsave
  icases Hsave with ⟨%γ, %xs, Hsave, #HT, %h⟩
  have hdata := h.2
  iunfold savedAt at Hsave
  icases Hsave with ⟨%src, %dst, %i, %m, %eof, %c, -, Hdst, Hm, Hb, -, -, %hs⟩
  obtain ⟨⟨id, v, hmem⟩, hrem⟩ := hsingle
  wp_apply (v3Manager.Restore.wp_proof s lg d b root R j i jr qd qr dst hr m (payload xs)
    hb hs.2.1 hs.2.2.1 hne hdb hsnap hparent htouch D T digest hdata.2 hashState hcmp hNew.restore
    size id v hsize hmem hrem name url token peers hcomma heq hurl hip hurllen hnz hempty hroot
    henv hfips hk hwd hwt hshort htmp htt hts hpf hctxlen)
    $$ [Hs Hpeers Htok HT Hd Hc Hdst Hm Hb Hr Hrn] as %err Hres
  · iframe; iframe #
    ipureintro; exact hoff
  iapply HΦ
  icases Hres with (Herr | ⟨%jp, Hrest⟩)
  · ileft; iexact Herr
  iright
  iexists jp, id
  isimp only [singleMember, membership.memberOfURLs] at Hrest
  isimp only [singleMember, membership.memberOfURLs]
  iframe Hrest
  ipureintro
  obtain ⟨L, rev, u, hin, hout⟩ := hdata.1
  exact ⟨Restore.history_eq _ _ _ _, L, rev, u, hin, hout _ _ _⟩

end Perennial.EtcdGrove.restore
