/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__publishV3.lean` (`server.go`), over its body
(prove-ps2-srvgoroutines, 2026-11-24, etcd-grove#42; until then a trust-boundary axiom): the request
`ClusterMemberAttrSetRequest{Member_ID: s.MemberID(), MemberAttributes: {Name, ClientUrls}}` of the
server's attributes (`srvAttrsRO`), then the retry loop: a non-blocking receive on `s.stopping` (closed: a
log line, return), `context.WithTimeout(s.ctx, timeout)`, `s.raftRequest` with the monitors' permission
(`srvMonitorPermitM`, `monitorReq`), `cancel()`, and on success `close(s.readych)` and a log line, on an
error a log line and another round. The log lines format the attributes field by field (the fork's
bc2b5f4d0), over the proved `fmt.Sprintf` of strings and `strings.Join`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__publishV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__hasPublishedAttributes
public import Spec.go_etcd_io.etcd.pkg.v3.notify.Notifier__Receive
public import Perennial.Proof.sync.atomic.Link
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Spec.fmt.Sprintf
public import Perennial.Spec.strings.Join
public import Perennial.Proof.strings.JoinBounded
public import Proof.fmt.OutLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.context.LibKeys
public import Proof.context.LibKeysChain
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `uint64` is not an interface type (`publishV3` calls `String()` on the server's `types.ID`). -/
instance notInterface_uint64_publish [GooseExts] : go.NotInterface go.uint64 :=
  ⟨by unfold go.uint64; trivial⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- `&pb.InternalRaftRequest{ClusterMemberAttrSet: r}` for `r` holding `m`. -/
def irrMemberAttrSet (m : apply.MemberAttrModel) : apply.IRRModel :=
  { apply.irrEmpty with clusterMemberAttrSet := some m }

/-- `publishV3`'s request is a monitor's (`monitorReq`): it names the server's own id. -/
theorem monitorReq_irrMemberAttrSet (lid : w64) (name : GoString) (urls : List GoString) :
    monitorReq lid (irrMemberAttrSet ⟨lid, name, urls⟩) := by
  unfold monitorReq irrMemberAttrSet
  refine ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> simp_all [apply.irrEmpty, apply.IRRModel.txn]
  · simp [apply.needAdminPermission, apply.irrEmpty]
  · simp [apply.noSideEffect, apply.irrEmpty]
  · simp [apply.dispatchKind, apply.irrEmpty]
  · intro a h; simp only [Option.some.injEq] at h; rw [← h]
  · intro v h; simp [apply.irrEmpty] at h

/-- `ctxValueFrom` is transitive. -/
theorem ctxValueFrom_trans' {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [_root_.Perennial.context.Assumptions]
    (a b c : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) a b ∗ _root_.Perennial.context.ctxValueFrom b c ⊢
      _root_.Perennial.context.ctxValueFrom a c := by
  iintro ⟨#H1, #H2⟩
  unfold _root_.Perennial.context.ctxValueFrom
  iintro !> %k %R %hk #Hv
  iapply H2
  · ipureintro; exact hk
  iapply H1
  · ipureintro; exact hk
  iexact Hv

/-- A child of `Background()` (`ctxValueFrom`) carries no span (`trace.spanCtxOk`). -/
theorem spanCtxOk_bgFrom' {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [_root_.Perennial.context.Assumptions]
    (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.backgroundCtxVal ctx ⊢
      trace.spanCtxOk ctx := by
  iintro ⟨#Hpkg, #Hf⟩
  iapply trace.spanCtxOk_of_spanCtxOkC
  iframe Hpkg
  iapply trace.spanCtxOkC_from _root_.Perennial.context.backgroundCtxVal ctx
  iframe Hf
  unfold trace.spanCtxOkC
  iexists (· = interface.nil)
  isplitl []
  · iintro !> %v %hv; ileft; ipureintro; exact hv
  iapply _root_.Perennial.context.ctxValue_background

end defs

/-- At most `etcdURLCountMax` strings of at most `etcdURLLenMax` bytes, joined by a separator of
at most one byte, stay below `strings.Join`'s length bound. -/
theorem urlsJoin_fits {n : Nat} {sep : GoString} (h : n ≤ etcdURLCountMax) (hs : sep.length ≤ 1) :
    n * (etcdURLLenMax + sep.length) < _root_.Perennial.strings.joinMax := by
  unfold etcdURLCountMax at h
  unfold etcdURLLenMax _root_.Perennial.strings.joinMax
  have : n * (1024 + sep.length) ≤ 64 * (1024 + 1) :=
    Nat.mul_le_mul h (by omega)
  omega

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.publishV3.wp_proof
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hCID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZD : zap.Duration.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    -- (pr-nocrash/etcd-22525) the snapshot watcher's: the notifier's `Receive`, the attribute check
    (hRecv : notify.Notifier.Receive.spec (GF := GF) (hG := hG))
    (hHPA : EtcdServer.hasPublishedAttributes.spec (GF := GF) (hG := hG)) :
    EtcdServer.publishV3.spec (GF := GF) (hG := hG) := by
  intro on s d E ρ γr
  wp_start as ⟨%Hon, Hperm, Hrc, #HrP, G1, #Hrd, #HsnA, #HNR⟩
  iunfold srvSnapNotify at HsnA
  icases HsnA with ⟨%san, #Hsaf, #Hsan, #HsaP⟩
  subst Hon
  iunfold srvMonitorPermitM at Hperm
  icases Hperm with ⟨#Hreq, #HlgOk, ⟨%lid, #Hmid, #Hprop⟩⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hch, #Hattr, Hlt, HRD⟩
  ihave #HattrRO := Hattr
  iunfold srvAttrsRO at Hattr
  icases Hattr with ⟨%name, %sl, %urls, #Hname, #Hcu, #Hsl, %Hufit⟩
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%log₀, #Hlb, -⟩, -, -, -, -, -, -, -,
    #Hstpf, #Hstpc, -, #Hlck⟩
  wp_auto
  wp_apply +noauto hMID s lid
  · iframe #
  wp_auto_lc 1
  -- the request `&ClusterMemberAttrSetRequest{Member_ID: lid, MemberAttributes: &Attributes{name, sl}}`,
  -- read-only
  ihave ⟨Hv1, %Hv1nn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v1»
  ihave ⟨Hr0, %Hr0nn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  iStructNamedSuffix Hv1 "A"
  iStructNamedSuffix Hr0 "R"
  ipersist NameA
  ipersist ClientUrlsA
  ipersist Member_IDR
  ipersist MemberAttributesR
  ihave #Hmas : apply.memberAttrSetIs «$r0_ptr» ⟨lid, name, urls⟩ $$ []
  · iunfold apply.memberAttrSetIs
    isplitr
    · ipureintro; exact Hr0nn
    iexists «$v1_ptr», sl
    iframe #
    ipureintro; exact Hv1nn
  -- `lg := s.Logger()`, with a slot of `lgMu`'s pool
  imod raftPool_borrowL (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 G1] with ⟨Hlr, Hloan⟩
  · iframe Hlc1 G1; iexact HrP
  wp_apply hLg s l $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  iapply fupd_wp
  imod raftLoanL_giveBack (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hlr] with G1
  · iframe
  imodintro
  (try wp_auto)
  -- the stop channel, `s.ctx`, the cluster
  iunfold stopChan at Hstpc
  icases Hstpc with ⟨%γs, #Hstop⟩
  ihave #Hstop' := Hstop
  iunfold ownStopChan at Hstop'
  icases Hstop' with ⟨%γch, #Hint, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, #Hcbg⟩⟩
  ihave #Hreq' := (isServerReqM_split E.authOn s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, #Hrcl, -⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hstrs : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Htyp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hmemp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hnpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ipersist s
  wp_for
  (try wp_auto)
  -- `select { case <-s.stopping: ...; return; default: }`
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, vd.stopping, γs
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownStopChan_is_chan $$ Hstop
      unfold nonblockingRecvAu
      isplit
      · iapply stop_chan_nonblocking_receive_inner vd.stopping γs γch _ _ $$ Hint
        iintro -
        (try wp_auto)
        wp_apply hMID s lid
        · iframe #
        (try wp_auto)
        wp_apply hIDS lid as %ids -
        (try wp_auto)
        wp_apply hZS as %f1 -
        (try wp_auto)
        wp_apply (_root_.Perennial.strings.Join_bounded_of wp_Join sl urls DFrac.discard go!" " etcdURLLenMax
          Hufit.2 (urlsJoin_fits Hufit.1 (by decide))) $$ [] as -
        · iframe #
        (try wp_auto)
        wp_apply (wp_slice_literal (V := GoInterface) (l := [_, _]))
        isplitr
        · ipureintro; rfl
        iintro %asl ⟨Hasl, -⟩
        (try wp_auto)
        wp_apply (fmt.wp_Sprintf_pure wp_Sprintf go!"{Name:%s ClientURLs:[%s]}" [.lit go!"{Name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!" ClientURLs:[", .dir none _root_.Perennial.fmt.verb_s, .lit go!"]}"] _ _ _ _ (by fmt_encode) ?fits ?pa)
          $$ [$Hasl] as %astr ⟨-, -⟩
        case pa =>
          (try rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]); (try simp only [List.set_cons_succ, List.set_cons_zero])
          exact .str _ _ _ (.str _ _ _ .nil)
        case fits => fmt_fits
        (try wp_auto)
        wp_apply hZS as %f2 -
        (try wp_auto)
        wp_apply hZD as %f3 -
        (try wp_auto)
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        (try wp_auto)
        wp_apply hWarn l _ _ $$ []
        · iframe #
        (try wp_auto)
        wp_for_post
        iapply HΦ
        iframe G1
      · itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  -- `default`: a round. `ctx, cancel := context.WithTimeout(s.ctx, timeout)`, a child of `Background()`
  (try wp_auto)
  wp_apply (lc := 1) context.wp_WithTimeout ctx cd d $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, #Hcf⟩
  · iframe #
  ihave #Hcbg' := ctxValueFrom_trans' _ _ _ $$ [Hcbg Hcf]
  · iframe Hcbg Hcf
  ihave #Hlib := context.libCtxOk_bgFrom cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave #Hspan := spanCtxOk_bgFrom' cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave #Hst := startTimeOk_of_bgFrom cctx $$ [Hctxp Hcbg']
  · iframe Hctxp Hcbg'
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk cctx $$ Hlib
  ihave #HtokR : □ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok cctx) tok) $$ []
  · iintro !> -; iexact Htk
  (try wp_auto)
  -- (pr-nocrash/etcd-22525, etcd-io/etcd#22525) the snapshot watcher. `var publishedBySnapshot
  -- atomic.Bool`, in an invariant (the watcher stores, this thread loads); `ctx` and `cancel` read-only
  ipersist ctx
  ipersist cancel
  ihave HpB : _root_.Perennial.sync.atomic.ownBool (GF := GF) publishedBySnapshot_ptr (DFrac.own 1) false
      $$ [publishedBySnapshot]
  · rw [_root_.Perennial.sync.atomic.ownBool_unseal]
    unfold _root_.Perennial.sync.atomic.ownBoolDef
    have e : (zero_val _root_.Perennial.sync.atomic.Bool') =
        ({ «_#0'» := zero_val _, v' := _root_.Perennial.sync.atomic.b32w false } :
          _root_.Perennial.sync.atomic.Bool') := rfl
    rw [← e]; iexact publishedBySnapshot
  imod inv_alloc (nroot .@ "etcdserver_publishV3_snap") ⊤
      iprop(∃ b : Bool, _root_.Perennial.sync.atomic.ownBool (GF := GF) publishedBySnapshot_ptr (DFrac.own 1) b)
      $$ [HpB] with #HpbI
  · iexists false; iexact HpB
  -- `s.snapshotApplied.Receive()`, the watcher's argument, with a slot of the pool (this thread's level 1)
  imod raftPool_borrowL (notifyReader san) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 G1] with ⟨Hnr, Hloan⟩
  · iframe Hlc1 G1; iexact HsaP
  wp_apply hRecv san $$ [Hnr] as %ach ⟨Hnr, #Hach⟩
  · iframe #; iframe Hnr
  iapply fupd_wp
  imod raftLoanL_giveBack (notifyReader san) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hnr] with G1
  · iframe
  imodintro
  (try wp_auto)
  -- `go func(applied) { ... }(...)`: the watcher, with a slot of the pool for its life (its thread
  -- token's level 1)
  ihave #Hcctx' := Hcctx
  iNamed Hcctx'
  wp_apply wp_fork_tok_body $$ []
  · iintro Htok
    wp_auto_lc 1
    imod raftPool_borrow (notifyReader san) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 Htok] with ⟨Hnr, Hloan⟩
    · iframe Hlc1 Htok; iexact HsaP
    ihave IH : iprop(∃ ch : Loc, "applied" ∷ applied_ptr ↦ ch ∗ "#Hch" ∷ notifyChan (GF := GF) ch ∗
        "Hnr" ∷ notifyReader (GF := GF) san ∗ "Hloan" ∷ raftLoan (GF := GF) (notifyReader san))
        $$ [applied Hnr Hloan]
    · iexists ach; simp only [named]; iframe; iframe #
    wp_for IH
    (try wp_auto)
    wp_apply HDone as %chD %γD #HcD
    (try wp_auto)
    ihave #Hchc := Hch
    iunfold notifyChan at Hchc
    icases Hchc with ⟨%γch, #Hchb⟩
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- `<-applied`: a snapshot applied (or a `Notify` before this receive)
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γch
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hchb
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hchb
      iintro ⟨-, -⟩
      (try wp_auto)
      -- `applied = s.snapshotApplied.Receive()`
      wp_apply hRecv san $$ [Hnr] as %ch' ⟨Hnr, #Hch'⟩
      · iframe #; iframe Hnr
      (try wp_auto)
      wp_apply hHPA s lid vq.cluster $$ [] as %b -
      · iframe #
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        iframe
        iexists ch'
        simp only [named]
        iframe; iframe #
      · -- published by the snapshot: `publishedBySnapshot.Store(true)`, `cancel()`, return
        wp_apply_core _root_.Perennial.sync.atomic.Bool.wp_Store $$ [] [-]
        · iexact Hapkg
        iinv HpbI with Hi Hclose
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hmask
        inext
        icases Hi with ⟨%bv, Hb⟩
        iexists bv
        iframe Hb
        iintro Hb
        imod Hmask with _
        imod Hclose $$ [Hb] with _
        · inext; iexists true; iexact Hb
        imodintro
        iapply fupd_wp
        imod raftLoan_giveBack (notifyReader san) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hnr] with Htok
        · iframe
        imodintro
        (try wp_auto)
        wp_apply Hcancel
        (try wp_auto)
        wp_for_post
        iframe Htok
        try (ipureintro; rfl)
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- `<-ctx.Done()`: the attempt is over, return
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply context.isContextDone_is_chan $$ HcD
      iapply context.isContextDone_receive _ _ _ _ $$ HcD
      iintro ⟨-, -⟩
      iapply fupd_wp
      imod raftLoan_giveBack (notifyReader san) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hnr] with Htok
      · iframe
      imodintro
      (try wp_auto)
      wp_for_post
      iframe Htok
      try (ipureintro; rfl)
    iapply BigAndL.bigAndL_nil.2
    itrivial
  (try wp_auto)
  -- `&pb.InternalRaftRequest{ClusterMemberAttrSet: req}`, every field but `Header` read-only
  ihave ⟨Hirr, %Hirrn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$a1»
  iStructNamed Hirr
  ipersist ID
  ipersist Range
  ipersist Put
  ipersist DeleteRange
  ipersist Txn
  ipersist Compaction
  ipersist LeaseGrant
  ipersist LeaseRevoke
  ipersist Alarm
  ipersist LeaseCheckpoint
  ipersist AuthEnable
  ipersist AuthDisable
  ipersist AuthStatus
  ipersist Authenticate
  ipersist AuthUserAdd
  ipersist AuthUserDelete
  ipersist AuthUserGet
  ipersist AuthUserChangePassword
  ipersist AuthUserGrantRole
  ipersist AuthUserRevokeRole
  ipersist AuthUserList
  ipersist AuthRoleList
  ipersist AuthRoleAdd
  ipersist AuthRoleDelete
  ipersist AuthRoleGet
  ipersist AuthRoleGrantPermission
  ipersist AuthRoleRevokePermission
  ipersist ClusterVersionSet
  ipersist ClusterMemberAttrSet
  ipersist DowngradeInfoSet
  ipersist DowngradeVersionTest
  ihave #HirrNo : irrNoHdrIs «$a1_ptr» (irrMemberAttrSet ⟨lid, name, urls⟩) $$ []
  · iunfold irrNoHdrIs
    simp only [irrMemberAttrSet, apply.irrEmpty, apply.optReqIs, apply.presentIs, apply.irrField]
    isplitr
    · ipureintro; exact Hirrn
    isplitr
    · have h0 : (W64 0 : w64) = 0 := by decide
      rw [h0]; iexact ID
    repeat (isplitr; · iexists _; iframe #; try (ipureintro; simp))
    iexists _; iframe #; try (ipureintro; simp)
  imod HNR with Hid
  -- `s.raftRequest(ctx, …)`, with the monitors' permission for the request
  wp_apply hRR s E ρ cctx { cd with Deadline := some dl, PDone := iprop(True), Done_gn := γc } tok «$a1_ptr» (irrMemberAttrSet ⟨lid, name, urls⟩) (fun _ _ => iprop(True))
      log₀ rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt HRD Hid Header]
    as %resp %err ⟨Hlt, HRD, -⟩
  · iframe; iframe #
    iapply Hprop
    ipureintro; exact monitorReq_irrMemberAttrSet lid name urls
  (try wp_auto)
  wp_apply Hcancel
  -- (pr-nocrash/etcd-22525) `if err != nil && publishedBySnapshot.Load() { err = nil }`
  wp_join iprop(∃ e : GoInterface, err_ptr ↦ e) at next with [err] as ⟨%err, err⟩
  · cases err with
    | nil =>
      (try wp_auto)
      wp_join_done
      try (iexists _; iframe)
    | ok ei =>
      (try wp_auto)
      wp_apply_core _root_.Perennial.sync.atomic.Bool.wp_Load $$ [] [-]
      · iexact Hapkg
      iinv HpbI with Hi Hclose
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      inext
      icases Hi with ⟨%bv, Hb⟩
      iexists bv
      iframe Hb
      iintro Hb
      imod Hmask with _
      imod Hclose $$ [Hb] with _
      · inext; iexists bv; iexact Hb
      imodintro
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        wp_join_done
        try (iexists _; iframe)
      · (try wp_auto)
        wp_join_done
        try (iexists _; iframe)
  (try wp_auto)
  by_cases he : err = GoInterface.nil
  · -- published: `close(s.readych)`, a log line, return
    subst he
    (try wp_auto)
    iunfold srvReadyCh at Hch
    icases Hch with ⟨%rdc, %γy, #Hrdf, Hown⟩
    (try wp_auto)
    wp_apply (wp_broadcast_chan_close rdc γy iprop(True)) $$ [$Hown] as -
    · iintro !>; itrivial
    (try wp_auto)
    wp_apply hMID s lid
    · iframe #
    (try wp_auto)
    wp_apply hIDS lid as %ids -
    (try wp_auto)
    wp_apply hZS as %f1 -
    (try wp_auto)
    wp_apply (_root_.Perennial.strings.Join_bounded_of wp_Join sl urls DFrac.discard go!" " etcdURLLenMax
          Hufit.2 (urlsJoin_fits Hufit.1 (by decide))) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (wp_slice_literal (V := GoInterface) (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    wp_apply (fmt.wp_Sprintf_pure wp_Sprintf go!"{Name:%s ClientURLs:[%s]}" [.lit go!"{Name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!" ClientURLs:[", .dir none _root_.Perennial.fmt.verb_s, .lit go!"]}"] _ _ _ _ (by fmt_encode) ?fits ?pa)
      $$ [$Hasl] as %astr ⟨-, -⟩
    case pa =>
      (try rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]); (try simp only [List.set_cons_succ, List.set_cons_zero])
      exact .str _ _ _ (.str _ _ _ .nil)
    case fits => fmt_fits
    (try wp_auto)
    wp_apply hZS as %f2 -
    (try wp_auto)
    wp_apply hCID vq.cluster vq.cid $$ []
    · iframe #
    (try wp_auto)
    wp_apply hIDS vq.cid as %cids -
    (try wp_auto)
    wp_apply hZS as %f3 -
    (try wp_auto)
    wp_apply hZD as %f4 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hInfo l _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iframe G1
  · -- failed: a log line, another round
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    (try wp_auto)
    wp_apply hMID s lid
    · iframe #
    (try wp_auto)
    wp_apply hIDS lid as %ids -
    (try wp_auto)
    wp_apply hZS as %f1 -
    (try wp_auto)
    wp_apply (_root_.Perennial.strings.Join_bounded_of wp_Join sl urls DFrac.discard go!" " etcdURLLenMax
          Hufit.2 (urlsJoin_fits Hufit.1 (by decide))) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (wp_slice_literal (V := GoInterface) (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    wp_apply (fmt.wp_Sprintf_pure wp_Sprintf go!"{Name:%s ClientURLs:[%s]}" [.lit go!"{Name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!" ClientURLs:[", .dir none _root_.Perennial.fmt.verb_s, .lit go!"]}"] _ _ _ _ (by fmt_encode) ?fits ?pa)
      $$ [$Hasl] as %astr ⟨-, -⟩
    case pa =>
      (try rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]); (try simp only [List.set_cons_succ, List.set_cons_zero])
      exact .str _ _ _ (.str _ _ _ .nil)
    case fits => fmt_fits
    (try wp_auto)
    wp_apply hZS as %f2 -
    (try wp_auto)
    wp_apply hZD as %f3 -
    (try wp_auto)
    wp_apply hZE as %f4 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hWarn l _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_for_post
    iframe

end proof

end EtcdGrove
end Perennial
