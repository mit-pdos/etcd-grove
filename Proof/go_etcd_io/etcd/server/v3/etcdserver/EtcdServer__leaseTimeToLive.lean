/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean`, over the body (`v3_server.go`;
2026-12-28, until then the trust boundary `leaseTimeToLive.implOk`). Lean-first (no Rocq counterpart).

On the leader, `leaseTimeToLiveAsPrimary`. Else the forwarding loop, as `LeaseRenew`'s: over a `context.WithTimeout`
child, `waitLeader`, then `TimeToLiveHTTP` to each of the leader's peer URLs, until one gives a reply or
`ErrLeaseNotFound`. Either comes with the leader's host having answered `/leases/internal` (`leasehttp.ttlAnswered`), so
the network allows such answers (`ttlAnswered_raft`) and the lease-TTL row, which says that it does not, is false there.
The errors of the other returns are not `ErrLeaseNotFound` (`errNotLeaseNotFound`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLiveAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.TimeToLiveHTTP
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.errors.Is
public import Spec.errors.IsCtxErr
public import Spec.errors.IsStatusErr
public import Proof.errors.CtxErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerUrls
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseNotFoundErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTTLResp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WithTimeoutWeak
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- etcd's no-leader error is a status error (`rpctypes`' package facts). -/
private theorem ttl_noLeader_statusErrOk :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro #Hp
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs, -⟩, -⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  iexact Hs

/-- An answer of a member of the server's network contradicts the lease-TTL row. -/
private theorem ttlAnswered_row (γ : SrvRaft) (γn : NetNames GF) (hN : γn.N = srvNet γ) :
    leasehttp.ttlAnswered (raftProto (netRh γn)) ⊢ □ (leaseTTLRow (GF := GF) γ -∗ False) := by
  iintro #H
  ihave %h := leasehttp.ttlAnswered_raft (netRh γn) $$ H
  iintro !> Hrow
  iunfold leaseTTLRow at Hrow
  icases Hrow with %hf
  ipureintro
  have h' : γn.N.lans := h
  rw [hN] at h'
  have h2 : γ.lans = true := h'
  rw [hf] at h2
  cases h2

set_option hygiene false in
/-- A return of an error (`err ≠ nil`, `HerrX`) that is not `ErrLeaseNotFound`: the deferred `cancel`, then the
postcondition. -/
local macro "ttl_err_" : tactic => `(tactic| (
  (try wp_auto)
  (try wp_for_post)
  (try wp_apply Hcancel)
  (try wp_auto)
  iapply HΦ
  iframe Htok Hetok Hrrd Hreq
  iright
  isplitr
  · ipureintro; exact ⟨rfl, nofun⟩
  iframe HerrX
  iintro !> %e #He Hi -
  iexfalso
  iunfold errNotLeaseNotFound at HneX
  iapply HneX $$ He Hi))

set_option hygiene false in
/-- The loop's end at the child's error `cerr` (`Hso : statusErrOk cerr`): `ErrTimeout` or `ErrCanceled`. -/
local macro "ttl_end" : tactic => `(tactic| (
  wp_apply (hIsS cerr (GoInterface.ok eD) none (Or.inr (Or.inr HvD))) $$ [] as %b1 -
  · iframe #; try iapply go_etcd_io.etcd.cache.v3.isDescs_none
  (try wp_auto)
  cases b1 with
  | true => (ihave #HerrX := HeToE; ihave #HneX := HneTo; ttl_err_)
  | false => (ihave #HerrX := HeCanE; ihave #HneX := HneCan; ttl_err_)))

set_option maxHeartbeats 4000000 in
theorem EtcdServer.leaseTimeToLive.wp_proofPeer [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hTAP : EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hHttp : leasehttp.TimeToLiveHTTP.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hIsC : errors.IsCtxErr.spec (GF := GF) (hG := hG))
    (hIsS : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG) := by
  intro s E ρ γr γl ctx cd r dq v m
  wp_start as ⟨#Hq, #Hplain, #Hr, #Hlr, #Hctx, #Hnet, #Hcause, #Hpool, Htok, %Hbound, #Hmlb, #Hprt, Hetok, Hrrd, Hreq⟩
  ihave #HpoolB := lease.lessorRdPoolB_intro γl Hbound $$ Hpool
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrtf, #Hrt⟩
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hq
  ihave #Hrf' := Hrf
  iunfold srvReqFieldsAtM at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, #Hfg, #Hfgok, -, #Het, #Htm, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, -, -, %Hcfg⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `if s.isLeader()`
  wp_apply (hIsL s rv.memberID) as %isl -
  · iframe #; iunfold srvAtomicU64 at Hlead; iunfold srvLeadInv; iexact Hlead
  (try wp_auto)
  cases isl with
  | true =>
    (try wp_auto)
    -- `return s.leaseTimeToLiveAsPrimary(ctx, r)`
    iapply wp_fupd
    wp_apply (hTAP s E ρ γr γl rv.electionTicks rv.tickMs false ctx cd r dq v m) $$ [Htok Hrrd Hreq]
      as %resp %err ⟨-, Hrrd, Htok, Hreq, Hres⟩
    · iframe #; iframe Htok Hrrd Hreq; rw [leaseCtx_false]; iexact Hctx
    icases Hres with (⟨%Herr, %x, Hx, %Hhn, %Hid, Hh, Hu, Hk, #Hat⟩ | ⟨%Hn, #He, #Hab⟩)
    · icombine Hh Hu Hk as Ho
      imod (ttlRespOwn_of_primary x ⊤) $$ Ho with Ho
      iunfold ttlRespOwn at Ho
      icases Ho with ⟨Hh, Hu, Hk⟩
      imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htok Hetok Hrrd Hreq
      ileft
      isplitr
      · ipureintro; exact Herr
      iexists x
      iframe Hx Hh Hu Hk
      isplitr
      · ipureintro; exact Hhn
      isplitr
      · ipureintro; exact Hid
      iintro !> -
      ileft
      iexact Hat
    · imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htok Hetok Hrrd Hreq
      iright
      isplitr
      · ipureintro; exact Hn
      iframe He
      iintro !> %e #He1 Hi -
      iapply Hab $$ He1 Hi
  | false =>
  (try wp_auto)
  -- the errors
  ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plz
  icases Hli with ⟨#Hnf, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf
  icases Hnf with ⟨%eNF, #HNF, %HNFl, -⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, -, #HsEV⟩, -⟩
  icases HsEV with ⟨-, -, -, #HECan, #HETo, -⟩
  ihave ⟨%eCan, #HeCan, #HeCanE⟩ := errVarLeaf_get _ $$ HECan
  ihave ⟨%eTo, #HeTo, #HeToE⟩ := errVarLeaf_get _ $$ HETo
  ihave #HneCan := errorsVar_notLeaseNotFound go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled
    go!"etcdserver: request cancelled" eCan
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) (by decide) $$ Perr Plz HeCan
  ihave #HneTo := errorsVar_notLeaseNotFound go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout
    go!"etcdserver: request timed out" eTo
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) (by decide) $$ Perr Plz HeTo
  -- `cctx, cancel := context.WithTimeout(ctx, s.Cfg.ReqTimeout())`
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) rv.electionTicks rv.tickMs as %tmo -
  · iframe #
  (try wp_auto)
  ihave #Hctxw := srvCtxWeak_of_isContext ctx cd $$ Hctx
  wp_apply v3rpc.wp_WithTimeout_parent ctx cd tmo $$ [Hetok]
    as %cctx %γc %cancel %dl ⟨-, Hetok, #Hcancel, #Hcctx, #Hcfld, #Hccause⟩
  · iframe #; iframe Hetok; try iPkgInit
  ihave #Hcvf := v3rpc.withTimeoutWeak_valueFrom ctx cctx $$ Hcfld
  (try wp_auto)
  ihave #Hnetw' : http.netCtxOk cctx $$ []
  · iapply http.netCtxOk_of_netCtxOkC
    isplitl []
    · iPkgInit
    iapply http.netCtxOkC_from
    iframe #
  ihave #Hcc := Hcctx
  iunfold v3rpc.ctxChildErr at Hcc
  iNamed Hcc
  -- `for cctx.Err() == nil`
  wp_for
  wp_apply HErr $$ [] as %ce -
  rcases ce with cei | _
  · -- the loop ends: the context's `Err()` is not `nil`
    (try wp_auto)
    simp only [reduceCtorEq, ↓reduceIte]
    cleanup_bool_decide
    try simp only [false_neq_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    (try wp_auto)
    -- `if errorspkg.Is(cctx.Err(), context.DeadlineExceeded)`
    wp_apply HErr $$ [] as %cerr #Hcv
    ihave #Prd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Prd
    icases Hri with ⟨-, -, -, -, -, -, -, -, #HDE⟩
    icases HDE with ⟨%eD, #HeD, %HlD, -⟩
    ihave %HvD := deadlineExceeded_value _ $$ Pctx HeD
    ihave #HtdD : (∃ m', go_etcd_io.etcd.cache.v3.descIs (GF := GF) (GoInterface.ok eD) m') $$ []
    · rw [HvD]
      iexists _
      iapply go_etcd_io.etcd.cache.v3.descIs_deadlineZero
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #HsoL := ttl_noLeader_statusErrOk $$ Prt
    (try wp_auto)
    icases Hcv with (%Hcn | #HcE | #HnL)
    · -- `nil` (the model does not keep `Err()` non-nil once it was)
      ihave #Hso : go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) cerr $$ []
      · iunfold go_etcd_io.etcd.cache.v3.statusErrOk; iintro !> %e %h; rw [Hcn] at h; cases h
      ttl_end
    · -- a context error
      wp_apply hIsC cerr (GoInterface.ok eD) $$ [] as %b1 -
      · iframe #
      (try wp_auto)
      cases b1 with
      | true => (ihave #HerrX := HeToE; ihave #HneX := HneTo; ttl_err_)
      | false => (ihave #HerrX := HeCanE; ihave #HneX := HneCan; ttl_err_)
    · -- etcd's no-leader error (the model's child may return its parent's)
      ihave #Hso := HsoL $$ HnL
      ttl_end
  (try wp_auto)
  simp only [_root_.decide_true, ↓reduceIte]
  (try wp_auto)
  -- `leader, err := s.waitLeader(cctx)`
  wp_apply (hWl s E ρ γr cctx _) $$ [] as %ldr %lerr Hl
  · iframe #; try (iapply v3rpc.ctxDoneErr_of_child; iexact Hcctx)
  (try wp_auto)
  icases Hl with (⟨%Hln, %mv, %urls, #Hm, #Hurls, %Hplain, #Hlurls⟩ | ⟨%Hln, #Hle, #HneL⟩)
  rotate_left
  · obtain ⟨rfl, Hne⟩ := Hln
    rcases lerr with lei | _
    · (ihave #HerrX := Hle; ihave #HneX := HneL; ttl_err_)
    · exact absurd rfl Hne
  subst Hln
  (try wp_auto)
  ihave %Hul := ownSlice_len $$ Hurls
  ihave #Hm2 := Hm
  iStructNamed Hm2
  iStructNamed RaftAttributes
  ihave #Plh : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp $$ []
  · iPkgInit
  ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plh
  icases Hlh with ⟨-, #Hpfx, -⟩
  (try wp_auto)
  -- `for _, url := range leader.PeerURLs`
  ihave IH : iprop(∃ (j : w64) (u : GoString), "i" ∷ i_ptr ↦ j ∗ "url" ∷ url_ptr ↦ u ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z mv.RaftAttributes'.PeerURLs'.len⌝) $$ [i url]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; constructor
    · decide
    · have := Hul.2; word
  wp_for IH
  try simp only [if_decide_bool_eq_true]
  wp_if_destruct
  · have Hlt : sint.nat j < urls.length := by unfold sint.nat at *; word
    obtain ⟨u, Hu⟩ : ∃ u, urls[sint.nat j]? = some u := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z mv.RaftAttributes'.PeerURLs'.len := ⟨Hj.1, Hif⟩
    rw [ite_eq_left Hbnd]
    icases ownSlice_elem_acc (sint.Z j) u _ DFrac.discard urls Hj.1 Hu $$ Hurls with ⟨#Hue, -⟩
    ihave ⟨Hreq, %Hrn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
    iStructNamedPrefix Hreq "Q"
    (try wp_auto)
    ihave Hreq : r ↦{dq} v $$ [Qstate QID QKeys QunknownFields QsizeCache]
    · iapply typedPointsto_combine _ _ _ Hrn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    -- `resp, err := leasehttp.TimeToLiveHTTP(cctx, r.ID, r.Keys, lurl, s.peerRt)`
    ihave ⟨%γn, %HN, #Hhosts⟩ := srvLeaderUrls_hosts _ urls $$ Hlurls
    ihave ⟨%h, %Hh, #Hpa⟩ := Hhosts $$ %u %(List.mem_of_getElem? Hu)
    obtain ⟨Hueq, Hhost⟩ := Hh
    ihave #Hcde := v3rpc.ctxDoneErr_of_child $$ Hcctx
    have Hurl : u ++ go!"/leases/internal" = go!"http://" ++ h ++ leaseInternalPath := by
      rw [Hueq]; rfl
    wp_apply (hHttp cctx _ v.ID' v.Keys' (u ++ go!"/leases/internal") h rt (raftProto (netRh γn))
        Hurl Hhost
        (leasehttp.raftProto_leaseNoStream (netRh γn)) (leasehttp.raftProto_ttlProtoOk (netRh γn))) $$ []
      as %resp %herr Hh
    try (· iframe #)
    (try wp_auto)
    icases Hh with (⟨%Hhn, %c, Hc, %Hcp, #Hans⟩ | ⟨%Hhn, #Hhe, #Hans⟩ | ⟨%Hhn, #Hhx⟩)
    · -- the leader's reply: `return resp.LeaseTimeToLiveResponse, nil`
      subst Hhn
      obtain ⟨Hcv, Hcs, t, hd, Hct, Hth, Hti⟩ := Hcp
      ihave #Hno := ttlAnswered_row ρ.raft.raft γn HN $$ Hans
      iunfold EtcdPb.leaseIntRespDecC at Hc
      iunfold EtcdPb.leaseIntRespDecSt at Hc
      icases Hc with ⟨-, %cv, Hcl, Hopt, -, -⟩
      rw [Hct]
      iunfold EtcdPb.optTtlRespDec at Hopt
      ihave ⟨%w, Hw, %Hwh, %Hwi, Ho⟩ := ttlRespOwn_of_dec cv.LeaseTimeToLiveResponse' t hd Hth (Hcv.2 t Hct)
        (leaseIntRespSize_key c t Hct Hcs) $$ Hopt
      iunfold ttlRespOwn at Ho
      icases Ho with ⟨Hhd, Huf, Hks⟩
      iStructNamedPrefix Hcl "C"
      (try wp_auto)
      wp_for_post
      wp_for_post
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iframe Htok Hetok Hrrd Hreq
      ileft
      isplitr
      · ipureintro; rfl
      iexists w
      iframe Hw Hhd Huf Hks
      isplitr
      · ipureintro; exact Hwh
      isplitr
      · ipureintro; exact Hwi.trans Hti
      iintro !> #Hrow
      iexfalso
      iapply Hno $$ Hrow
    · -- the lessor's `ErrLeaseNotFound` (`404`)
      obtain ⟨rfl, Hhn⟩ := Hhn
      ihave #Hno := ttlAnswered_row ρ.raft.raft γn HN $$ Hans
      rcases herr with hei | _
      rotate_left
      · exact absurd rfl Hhn
      (try wp_auto)
      ihave #HT := applyErrIs_tree _ $$ Hhe
      ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNF)
      have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
      wp_apply hIs S M _ (GoInterface.ok eNF) hpt (HS.2 hpt) $$ [] as %b -
      · iframe #; ipureintro; exact HS.1
      (try wp_auto)
      cases b with
      | true =>
        (try wp_auto)
        (try wp_for_post)
        (try wp_for_post)
        wp_apply Hcancel
        (try wp_auto)
        iapply HΦ
        iframe Htok Hetok Hrrd Hreq
        iright
        isplitr
        · ipureintro; exact ⟨rfl, nofun⟩
        iframe Hhe
        iintro !> %e - - #Hrow
        iexfalso
        iapply Hno $$ Hrow
      | false =>
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, u
        iframe
        ipureintro; constructor <;> word
    · -- another error: the next URL
      obtain ⟨rfl, Hhn⟩ := Hhn
      rcases herr with hei | _
      rotate_left
      · exact absurd rfl Hhn
      (try wp_auto)
      iunfold leasehttp.notLeaseNotFound at Hhx
      ihave #Hnm := Hhx $$ %eNF HNF
      iunfold errors.noMatchTree at Hnm
      icases Hnm with ⟨%S, %M, #Htree, %HS, -⟩
      have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
      wp_apply hIs S M _ (GoInterface.ok eNF) hpt HS.2.1 $$ [] as %b ⟨-, -, %Hb⟩
      · iframe #; ipureintro; exact HS.1
      have hb : b = false := by
        cases b
        · rfl
        · exfalso
          obtain ⟨ii, hS, hii⟩ := Hb eNF rfl HNFl.1 Hhn rfl
          obtain ⟨hne, hM⟩ := HS.2.2 ii hS
          rcases hii with h | h
          · exact hne h
          · exact hM h
      subst hb
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, u
      iframe
      ipureintro; constructor <;> word
  · (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_for_post
    iframe

/-- `leaseTimeToLive.spec`, `specPeer` under `leasePeersOk`, which it does not need. -/
theorem EtcdServer.leaseTimeToLive.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hTAP : EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hHttp : leasehttp.TimeToLiveHTTP.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hIsC : errors.IsCtxErr.spec (GF := GF) (hG := hG))
    (hIsS : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseTimeToLive.spec (GF := GF) (hG := hG) :=
  fun _ => EtcdServer.leaseTimeToLive.wp_proofPeer hIsL hTAP hWl hHttp hReqT hIs hIsC hIsS

end proof

end EtcdGrove
end Perennial
