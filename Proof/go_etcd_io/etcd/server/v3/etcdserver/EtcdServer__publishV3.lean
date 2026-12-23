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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyPublished
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn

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
  refine ⟨⟨?_, ?_, Or.inl ?_⟩, ?_, ?_⟩
  · simp [apply.needAdminPermission, apply.irrEmpty]
  · simp [apply.noSideEffect, apply.irrEmpty]
  · simp [apply.dispatchKind, apply.irrEmpty]
  · intro a h; simp only [Option.some.injEq] at h; rw [← h]
  · intro v h; simp [apply.irrEmpty] at h

end defs

/-- **The request `publishV3` proposes leaves room for its header** (landing B1, #91): the member's name is below
`2 ^ 20` bytes, its client URLs at most `etcdURLCountMax` of at most `etcdURLLenMax` bytes (`srvAttrsRO`). -/
theorem irrSizeOk_memberAttrs (lid : w64) (name : GoString) (urls : List GoString) (hn : name.length < 2 ^ 20)
    (hc : urls.length ≤ etcdURLCountMax) (hl : ∀ u ∈ urls, u.length ≤ etcdURLLenMax) :
    EtcdPb.irrSizeOk { EtcdPb.irrEmpty with clusterMemberAttrSet := some ⟨lid, some ⟨name, urls, []⟩, []⟩ } := by
  have hrep : EtcdPb.bytesRepSize urls ≤ 64 * 2050 := by
    refine Nat.le_trans (EtcdPb.bytesRepSize_le_costs urls) ?_
    have hsum : ∀ l : List GoString, (∀ u ∈ l, u.length ≤ 1024) →
        (l.map fun k => 2 + 2 * k.length).sum ≤ l.length * 2050 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        have h1 := h a List.mem_cons_self
        have h2 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have h1 := hsum urls hl
    have h2 : urls.length ≤ 64 := hc
    omega
  have hname : EtcdPb.lenSize name ≤ 10 + name.length := by
    unfold EtcdPb.lenSize
    split
    · omega
    · have := EtcdPb.varintSize_le_nine (n := name.length) (by omega)
      omega
  have hid : EtcdPb.varSize lid ≤ 11 := by
    unfold EtcdPb.varSize
    split
    · omega
    · have := varintSize_le_of_lt128 9 (uint.nat lid)
        (Nat.lt_of_lt_of_le (BitVec.isLt lid) (by decide))
      omega
  have hat : EtcdPb.attrsSize ⟨name, urls, []⟩ < 2 ^ 21 := by
    unfold EtcdPb.attrsSize; simp only [List.length_nil]; omega
  have hv := EtcdPb.varintSize_le_nine (n := EtcdPb.attrsSize ⟨name, urls, []⟩) (by omega)
  have hsz : EtcdPb.clusterMemberAttrSetReqSize ⟨lid, some ⟨name, urls, []⟩, []⟩ < EtcdPb.reqSizeMax := by
    unfold EtcdPb.clusterMemberAttrSetReqSize EtcdPb.reqSizeMax
    simp only [Option.map_some, EtcdPb.optLenSize, List.length_nil]
    omega
  have key : ∀ c : EtcdPb.ClusterMemberAttrSetReqC, EtcdPb.clusterMemberAttrSetReqSize c < EtcdPb.reqSizeMax →
      EtcdPb.irrSizeOk { EtcdPb.irrEmpty with clusterMemberAttrSet := some c } := fun c h => by irr_size h
  exact key _ hsz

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

private def publishResult (floor : Bool) (H L : List EntryModel) : IProp GF :=
  bif floor then iprop(⌜publishFloor H L⌝) else iprop(True)

private theorem publishResult_ok (floor on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (H : List EntryModel) :
    srvReqLogLb (GF := GF) γ H ∗ reqPropOkM on γ γk Gb rq (fun _ _ => iprop(True)) ⊢
      reqPropOkFor floor on γ γk Gb rq (fun _ => publishResult floor H) := by
  cases floor
  · iintro ⟨-, Hok⟩
    ihave Hok := reqPropOkMC_intro on γ γk Gb rq _ $$ Hok
    iExactEq Hok; rfl
  iintro ⟨#HH, Hok⟩
  simp only [reqPropOkFor, Bool.cond_true, reqPropOkPublish]
  iexists H
  iframe HH
  isplitl
  · iapply reqPropOkMC_intro $$ Hok
  ipureintro; rfl

private theorem publishResult_floor (floor : Bool) (H L : List EntryModel)
    (hH : floor = false → H = []) :
    publishResult (GF := GF) floor H L ⊢ ⌜publishFloor H L⌝ := by
  cases floor
  · iintro -; ipureintro
    rw [hH rfl]; exact List.nil_prefix
  iintro Hp; iExactEq Hp; rfl

/-- The publish goroutine releases the ready channel only on a successful
raft request. The closer takes the request's committed prefix and publication. -/
theorem EtcdServer.publishV3.wp_proofAfter (floor : Bool) [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.specFloor (GF := GF) (hG := hG) floor)
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hCID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZD : zap.Duration.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    EtcdServer.publishV3.specAfter (GF := GF) (hG := hG) floor := by
  intro on s d E ρ γr
  wp_start as ⟨%HonR, Hperm, Hrc, #HrP, G1, #Hrd, #HNR⟩
  obtain ⟨Hon, Hrr⟩ := HonR
  subst Hon
  iunfold srvMonitorPermitM at Hperm
  icases Hperm with ⟨#Hreq, #HlgOk, ⟨%lid, #Hmid, #Hprop⟩⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  iunfold srvPublishResAfter at Hrc
  icases Hrc with ⟨%H, %hH, #Hhigh, Hch, #Hattr, Hlt, HRD⟩
  iunfold srvAttrsRO at Hattr
  icases Hattr with ⟨%name, %sl, %urls, #Hname, #Hcu, #Hsl, %Hufit⟩
  obtain ⟨Hnfit, Hufit⟩ := Hufit
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%log₀, #Hlb, -⟩, #Hai, -, -, -, -, -, -,
    #Hstpf, #Hstpc, -, #Hlck, -⟩
  wp_auto
  wp_apply +noauto hMID s lid
  · iframe #
  wp_auto_lc 1
  -- the request `&ClusterMemberAttrSetRequest{Member_ID: lid, MemberAttributes: &Attributes{name, sl}}`,
  -- read-only
  imod EtcdPb.attrs_freeze_lit _ _ DFrac.discard urls ⊤ $$ [«$v1»] with #HaF
  · iframe «$v1»; isplitr; · ipureintro; rfl
    iexact Hsl
  imod EtcdPb.clusterMemberAttrSetReq_freeze_lit _ _ ⟨name, urls, []⟩ ⊤ $$ [«$r0»] with #HrF
  · iframe «$r0»; isplitr; · ipureintro; rfl
    iexact HaF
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
  ihave #Hreq' := (isServerReqM_split ρ.kv.au s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, -⟩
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
  wp_apply context.wp_WithTimeout ctx cd d $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, #Hcf⟩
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
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok cctx) tok) $$ []
  · iintro !> -; iexact Htk
  (try wp_auto)
  -- `&pb.InternalRaftRequest{ClusterMemberAttrSet: req}`, every field but `Header` read-only
  ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with clusterMemberAttrSet := some ⟨lid, some ⟨name, urls, []⟩, []⟩ } _ (irrMemberAttrSet ⟨lid, name, urls⟩)
    ⟨nofun, nofun, nofun, nofun, fun m h => by cases h; rfl, nofun⟩ rfl (irrSizeOk_memberAttrs lid name urls Hnfit Hufit.1 Hufit.2) $$ [«$a1»]
  · iframe «$a1»
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
    repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
    first | (ipureintro; trivial) | (iExactEq HrF; rfl)
  imod HNR with Hid
  -- `s.raftRequest(ctx, …)`, with the monitors' permission for the request
  wp_apply hRR s E ρ cctx { cd with Deadline := some dl, PDone := iprop(True), Done_gn := γc } tok «$a1_ptr» (irrMemberAttrSet ⟨lid, name, urls⟩) (fun _ => publishResult floor H) iprop(True)
      log₀ rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt HRD Hid Hirr]
    as %resp %err ⟨Hlt, HRD, Hpub⟩
  · iframe; iframe #
    isplit
    · itrivial
    iapply publishResult_ok
    isplitr
    · iexact Hhigh
    iapply Hprop
    ipureintro; exact monitorReq_irrMemberAttrSet lid name urls
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  by_cases he : err = GoInterface.nil
  · -- published: `close(s.readych)`, a log line, return
    subst he
    (try wp_auto)
    icases Hpub with (⟨-, %hm, %rq, %L, -, #HL, Hokw, #Hafter, #Hmark, -⟩ | ⟨%hbad, -⟩)
    rotate_left
    · exact absurd rfl hbad.2
    iunfold appliedOkM at Hokw
    icases Hokw with ⟨%x, %x', %o, %skip, -, -, -, -, #Hwit, -⟩
    iapply fupd_wp
    -- (#102 item 6) the entry the apply thread triggered is past the bootstrap log
    imod appliedWit_boot s E γr x'.log $$ [Hai Hwit] with #Hboot
    · iframe Hai; rw [← Hrr]; iexact Hwit
    imod Hch $$ [] with Hch
    · iunfold readyPublished
      iexists rq, L
      iframe HL Hafter Hhigh
      isplitr
      · iapply publishResult_floor floor H L hH $$ Hmark
      iunfold srvBootApplied; rw [Hrr]; iexact Hboot
    imodintro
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

/-- The plain publisher keeps of the publication only that the bootstrap log is applied. -/
theorem EtcdServer.publishV3.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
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
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    EtcdServer.publishV3.spec (GF := GF) (hG := hG) := by
  have hPub := EtcdServer.publishV3.wp_proofAfter false hMID hLg hRR hIDS hCID hZS hZD hZE hInfo hWarn wp_Sprintf wp_Join
  intro on s d E ρ γr
  iintro %Φ ⟨#Hp, %Hon, Hperm, Hrc, #Hpool, G1, #Hrd, #HNR⟩ HΦ
  iapply fupd_wp
  imod monoListLbOwn_nil (GF := GF) (A := EntryModel) ρ.raft.raft.log with #Hnil
  imodintro
  iapply (hPub on s d E ρ γr) $$ [Hperm Hrc G1] HΦ
  iunfold srvPublishRes at Hrc
  icases Hrc with ⟨Hch, Hattr, Hlt, HRD⟩
  iframe Hp Hperm Hpool G1 Hrd HNR
  isplitr
  · ipureintro; exact Hon
  iunfold srvPublishResAfter
  iexists []
  iframe Hattr Hlt HRD
  isplitr
  · ipureintro; exact fun _ => rfl
  isplitr
  · iunfold srvReqLogLb; iexact Hnil
  iintro Hpub
  iapply Hch
  iapply readyPublished_boot $$ Hpub

end proof

end EtcdGrove
end Perennial
