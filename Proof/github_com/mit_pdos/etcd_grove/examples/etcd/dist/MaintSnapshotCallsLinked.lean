/- A standalone client for a single source address. The same handler
and backup file are used for both calls. A failed Save skips Restore. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotRestoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientBootLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.NewV3
public import Proof.go_uber_org.zap.NewNop
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env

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
def snapshotCalls [GoSemanticsFunctions] (ep d b out name url token : GoString) (size timeout : w64) : Expr :=
  let epsE := etcd_dist.nodesLitE [ep]
  let peersE := etcd_dist.nodesLitE [url]
  let cfgE := App (Val (GoInstruction (CompositeLiteral go_etcd_io.etcd.client.v3.Config.ty)))
    (LiteralValue [
      KeyedElement (some (KeyField go!"Endpoints")) (ElementExpression (go.GoType.SliceType go.string) (Var "eps")),
      KeyedElement (some (KeyField go!"Logger")) (ElementExpression (go.GoType.PointerType go_uber_org.zap.Logger.ty) (Var "lg"))])
  let rcE := App (Val (GoInstruction (CompositeLiteral RestoreConfig.ty)))
    (LiteralValue [
      KeyedElement (some (KeyField go!"SnapshotPath")) (ElementExpression go.string (Val #(child d b))),
      KeyedElement (some (KeyField go!"Name")) (ElementExpression go.string (Val #name)),
      KeyedElement (some (KeyField go!"OutputDataDir")) (ElementExpression go.string (Val #(child d out))),
      KeyedElement (some (KeyField go!"PeerURLs")) (ElementExpression (go.GoType.SliceType go.string) (Var "peers")),
      KeyedElement (some (KeyField go!"InitialCluster")) (ElementExpression go.string (Val #(name ++ go!"=" ++ url))),
      KeyedElement (some (KeyField go!"InitialClusterToken")) (ElementExpression go.string (Val #token)),
      KeyedElement (some (KeyField go!"InitialMmapSize")) (ElementExpression go.uint64 (Val #size))])
  let: "eps" := epsE in
  let: "peers" := peersE in
  let: "lg" := (@! go_uber_org.zap.NewNop) #() in
  let: "s" := (@! NewV3) "lg" in
  let: "ctx" := (@! context.WithTimeout) ((@! context.Background) #()) #(timeout) in
  let: "cfg" := cfgE in
  let: "rc" := rcE in
  let: "r" := MethodResolve Manager.ty go!"Save" "s" (Fst "ctx") "cfg" #(child d b) in
  (Snd "ctx") #() ;;
  (if: (Snd "r") =⟨go.error⟩ #GoInterface.nil then
    (MethodResolve Manager.ty go!"Restore" "s" "rc" ;; #())
   else #())

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]
open EtcdPb Net etcd_dist client
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]

variable [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt netExt] [π : NetProtoGS]

open CorruptionCheck
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Assumptions]
set_option synthInstance.maxHeartbeats 400000

theorem wp_snapshotCalls
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (i : Nat) (m : Member) (hm : dep.members[i]? = some m)
    (st : OsState) (d b out : GoString) (j jr : Ino)
    (hi : FsInit st) (hdir : (d, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j out = some (.dir jr))
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hb : NameOk b) (hp : st.fs.treeDur.entry j (b ++ go!".part") = none)
    (habs : st.fs.treeDur.entry j b = none)
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (hsnap : (child (child (child d out) go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child (child d out) go!"member"))
    (htouch : PathFits (child (child (child (child d out) go!"member") go!"snap") go!".touch"))
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (name url token : GoString) (timeout : w64)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (hfips : crypto.fips140.GodebugFips140Off)
    (hwd : PathFits (child (child (child d out) go!"member") go!"wal")) (hwt : PathFits (child (child (child (child d out) go!"member") go!"wal") go!".touch"))
    (hshort : (child (child (child d out) go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child (child d out) go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child (child d out) go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child (child d out) go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child (child d out) go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗ threadTok ∗
    Net.fsStartResG hG.goose_localGS st ∗
    snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD i (W64 0)) Sha256Stream.digest ⊢
  WP (snapshotCalls m.client d b out name url token size timeout) {{ v, ⌜v = #()⌝ }} := by
  iintro ⟨#Hpkg, Htok, Hfs, #Haddr⟩
  have hep : Net.addrOk m.client = true :=
    hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? hm, m.client_mem_addrs⟩))
  unfold snapshotCalls
  wp_bind (nodesLitE [m.client])
  iapply wp_nodesLitE
  iintro %eps Heps
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  wp_pure
  wp_pure
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peers ⟨Hpeers, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_pures
  wp_apply zap.NewNop.wp_proofEmpty as %lg ⟨#Hlg, #Hname⟩
  wp_pures
  wp_apply NewV3.wp_proof lg $$ [$Hpkg] as %s Hs
  wp_pures
  wp_apply context.wp_Background
  wp_pures
  wp_apply (client.wp_WithTimeout_bg context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    rpctypesEtcdError_asTarget timeout) as %ci %cd %cancel ⟨#Hcancel, #Hctx, -, #Hci, -⟩
  let V := Classical.choice (etcd_putget_dist.wenv_nonempty (GF := GF) mvcc.api.mvccApi_names_nonempty_law_holds)
  wp_apply (wp_save_restore kf c dep hd i m hm s lg ({ (zero_val go_etcd_io.etcd.client.v3.Config) with Endpoints' := eps, Logger' := lg }) st d b out j jr hi hdir hout hem hb hp habs
    ci V rfl hclean hpath hfits cd hconn hread hsnap hparent htouch size hsize name url token (slice.mk peers (W64 1) (W64 1))
    hcomma heq hurl hip hurllen hnz henv hfips hwd hwt hshort htmp htt hts hpf hctxlen)
    $$ [Hs Htok Hfs Hpeers] as %vs %err Hres
  · iframe; iframe #
    isplitr
    · iunfold clientCfgOk
      simp only
      iframe #
      isplitr
      · iexists 0; iapply noProxyOptsAt_nil
      ipureintro
      exact ⟨plainEndpoints_singleton _ (addrOk_plainEndpoint hep), rfl, rfl, rfl, by change sint.Z (W64 0) ≤ 0; decide, by change sint.Z (W64 0) ≤ 0; decide, rfl, rfl⟩
    ipureintro; exact etcdVerifyOff_of_env henv
  wp_pures
  wp_apply Hcancel
  icases Hres with (%he | ⟨%he, %cid, %mid, %D, %T, -, Hpub, Hr⟩)
  · cases err with
    | nil => exact absurd rfl he
    | ok _ => wp_auto; ipureintro; rfl
  subst err
  wp_auto
  wp_bind (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Restore")) _)
  ihave Hwp := Hr $$ Hpub
  ihave Hrun := wp_wand (Ψ := fun v : val => (iprop(WP (Seq (Val v) (Val #())) {{ w, ⌜w = #()⌝ }}) : IProp GF)) $$ Hwp []
  · iintro %v ⟨%re, %he, -⟩
    subst v
    wp_auto
    ipureintro; rfl
  iExactEq Hrun; rfl

end Perennial.EtcdGrove.restore
