/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean`, over the real body
(`v3_server.go`; until 2026-12-22 the axioms `implOk` and `implOk_peerProto`). Lean-first.

On the leader, `leaseTimeToLiveAsPrimary`. Otherwise the forwarding, as `LeaseRenew`'s (`EtcdServer__LeaseRenew.lean`):
over the `context.WithTimeout` child `cctx`, `waitLeader`, then `TimeToLiveHTTP` to each of the leader's peer URLs, whose
hosts speak the raft protocol (`srvLeaderUrls`), which answers `/leases/internal` decodably (`raftProto_ttlProtoOk`);
the decoded reply is owned at every level (`leaseIntRespDecSt`). After the loop, `ErrTimeout` or `ErrCanceled`.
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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WithTimeoutWeak
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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

/-- The lessor's `ErrLeaseNotFound` (`leaseInit`): a leaf. -/
private theorem ttlNotFound [_root_.Perennial.errors.Assumptions] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
        GoInterface.ok e ∗ ⌜errLeaf e⌝ := by
  iintro #Hpkg
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨#Hnf, -⟩
  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at Hnf
  icases Hnf with ⟨%e, #He, %Hl, -⟩
  iexists e
  iframe He
  ipureintro; exact Hl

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

private theorem ttlKeysLen_mem : ∀ (kss : List (List w8)) (k : List w8), k ∈ kss → k.length ≤ ttlKeysLen kss
  | [], k, h => by cases h
  | k' :: ks, k, h => by
    have h2 : ttlKeysLen (k' :: ks) = k'.length + 16 + ttlKeysLen ks := by simp [ttlKeysLen]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ttlKeysLen_mem ks k h; omega

/-- The keys of an owned decoded reply, each with its length bound (`leaseTimeToLive`'s shape). -/
private theorem ttlKeys_of_own (ss : List GoSlice) : ∀ ks : List (List w8),
    (∀ k ∈ ks, k.length < 2 ^ 63 - 1) →
    ([∗list] s;k ∈ ss;ks, s ↦* k) ⊢
      ([∗list] kb ∈ ss, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝ : IProp GF) := by
  induction ss with
  | nil => intro ks _; iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons s ss ih =>
    intro ks hk
    cases ks with
    | nil => iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
    | cons k ks =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hk, H⟩
      ihave %hl := ownSlice_len $$ Hk
      ihave H := ih ks (fun k' h' => hk k' (List.mem_cons_of_mem _ h')) $$ H
      iapply (BigSepL.bigSepL_cons (Φ := fun _ kb => iprop(∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝))).2
      iframe H
      iexists k
      iframe Hk
      ipureintro
      have h1 := hk k List.mem_cons_self
      have h2 := hl.1
      have h3 := hl.2
      unfold sint.nat at h2
      word

set_option hygiene false in
/-- A return of an error of the forwarding (`err ≠ nil`, `Herr : applyErrIs err`): the deferred `cancel()`, then the
postcondition's error arm. -/
local macro "ttl_err" Herr:ident : tactic => `(tactic| (
  (try wp_auto)
  (try wp_for_post)
  (try wp_for_post)
  (try wp_apply Hcancel)
  (try wp_auto)
  iapply HΦ
  iframe Htok Hetok Hrrd Hr
  iright
  isplitr
  · ipureintro; exact ⟨rfl, nofun⟩
  iexact $Herr))

set_option maxHeartbeats 4000000 in
/-- **`leaseTimeToLive` over its body.** -/
theorem EtcdServer.leaseTimeToLive.wp_proofPeer
    (hPrim : EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hHttp : leasehttp.TimeToLiveHTTP.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hIsC : errors.IsCtxErr.spec (GF := GF) (hG := hG))
    (hIsS : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG) := by
  intro s E ρ γr γl ctx cd r dq v
  wp_start as ⟨#Hq, #Hrdm, #Hlr, #Hprt, #Hctx, #Hnet, #Hcause, #Hpool, Htok, %Hbound, Hetok, Hrrd, Hr⟩
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrtf, #Hrt⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hq
  ihave #Hrf' := Hrf
  iunfold srvReqFieldsAtM at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, #Hmid, #Hlead, -, -, -, -, -, -, -, %Hcfg⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `if s.isLeader()`
  wp_apply (hIsL s rv.memberID) as %isl -
  · iframe #; iunfold srvAtomicU64 at Hlead; iunfold srvLeadInv; iexact Hlead
  (try wp_auto)
  cases isl with
  | true =>
    -- the leader: `s.leaseTimeToLiveAsPrimary(ctx, r)`
    (try wp_auto)
    ihave #HpoolB := lease.lessorRdPoolB_intro γl Hbound $$ Hpool
    wp_apply (hPrim s E ρ γr γl rv.electionTicks rv.tickMs false ctx cd r dq v) $$ [Htok Hrrd Hr]
      as %resp %err ⟨-, Hrrd, Htok, Hr, Hres⟩
    · rw [leaseCtx_false]; iframe #; iframe
    (try wp_auto)
    iapply HΦ
    iframe Htok Hetok Hrrd Hr
    icases Hres with (⟨%He, %x, Hx, %Hh, %Hid, ⟨%hv, Hhv, Hhu⟩, Hxu, ⟨%kbs, %kss, Hkbs, Hkss, %Hks⟩⟩ | ⟨%He, #Hae⟩)
    · ileft
      isplitr
      · ipureintro; exact He
      iexists x
      iframe Hx
      isplitr
      · ipureintro; exact Hh
      isplitr
      · ipureintro; exact Hid
      isplitl [Hhv Hhu]
      · iexists hv; iframe Hhv; iexists []; iframe Hhu; ipureintro; exact ufWire_nil _
      isplitl [Hxu]
      · iexists []; iframe Hxu; ipureintro; exact ufWire_nil _
      iexists kbs
      iframe Hkbs
      iapply ttlKeys_of_own kbs kss _ $$ Hkss
      intro k hk
      have h1 : k.length ≤ ttlKeysLen kss := ttlKeysLen_mem kss k hk
      unfold ttlKeysSmall at Hks
      omega
    · iright; iframe Hae; ipureintro; exact He
  | false =>
  (try wp_auto)
  -- `cctx, cancel := context.WithTimeout(ctx, s.Cfg.ReqTimeout())`
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) rv.electionTicks rv.tickMs as %tmo -
  · iframe #
  (try wp_auto)
  ihave #Hctxw := srvCtxWeak_of_isContext ctx cd $$ Hctx
  wp_apply v3rpc.wp_WithTimeout_parent ctx cd tmo $$ [Hetok]
    as %cctx %γc %cancel %dl ⟨-, Hetok, #Hcancel, #Hcctx, #Hcfld, #Hccause⟩
  · iframe #; iframe Hetok
  ihave #Hcvf := v3rpc.withTimeoutWeak_valueFrom ctx cctx $$ Hcfld
  (try wp_auto)
  ihave #Hcnet : http.netCtxOk cctx $$ []
  · iapply http.netCtxOk_of_netCtxOkC
    iframe Pctx
    iapply http.netCtxOkC_from
    iframe #
  ihave #Hcde := v3rpc.ctxDoneErr_of_child $$ Hcctx
  ihave #Hcc := Hcctx
  iunfold v3rpc.ctxChildErr at Hcc
  iNamed Hcc
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave ⟨%eNF, #HNF, %HNFl⟩ := ttlNotFound $$ Hlp
  have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
  -- `for cctx.Err() == nil`
  wp_for
  wp_apply HErr $$ [] as %ce -
  rcases ce with cei | _
  · -- the loop ends: `if errorspkg.Is(cctx.Err(), context.DeadlineExceeded)`
    (try wp_auto)
    cleanup_bool_decide
    try simp only [false_neq_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply HErr $$ [] as %cerr #Hcv
    ihave Hinit : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hinit with ⟨-, ⟨-, -, -, -, #HsEV⟩, -⟩
    icases HsEV with ⟨-, -, -, #HECan, #HETo, -⟩
    ihave ⟨%eCan, #HeCan, #HeCanE⟩ := errVarLeaf_get _ $$ HECan
    ihave ⟨%eTo, #HeTo, #HeToE⟩ := errVarLeaf_get _ $$ HETo
    ihave #Prd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
    · iPkgInit
    ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Prd
    icases Hri with ⟨-, -, -, -, -, -, -, -, #HDE⟩
    icases HDE with ⟨%eD, #HeD, %HlD, -⟩
    ihave %HvD := deadlineExceeded_value _ $$ Pctx HeD
    -- (#45) the target's description, which `errors.Is` takes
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
      wp_apply (hIsS cerr (GoInterface.ok eD) none (Or.inr (Or.inr HvD))) $$ [] as %b1 -
      · iframe #; try iapply go_etcd_io.etcd.cache.v3.isDescs_none
      (try wp_auto)
      cases b1 with
      | true => ttl_err HeToE
      | false => ttl_err HeCanE
    · wp_apply hIsC cerr (GoInterface.ok eD) $$ [] as %b1 -
      · iframe #
      (try wp_auto)
      cases b1 with
      | true => ttl_err HeToE
      | false => ttl_err HeCanE
    · ihave #Hso := HsoL $$ HnL
      wp_apply (hIsS cerr (GoInterface.ok eD) none (Or.inr (Or.inr HvD))) $$ [] as %b1 -
      · iframe #; try iapply go_etcd_io.etcd.cache.v3.isDescs_none
      (try wp_auto)
      cases b1 with
      | true => ttl_err HeToE
      | false => ttl_err HeCanE
  (try wp_auto)
  try simp only [_root_.decide_true, ↓reduceIte]
  (try wp_auto)
  -- `leader, err := s.waitLeader(cctx)`
  wp_apply (hWl s E ρ γr cctx _) $$ [] as %ldr %lerr Hl
  · iframe #
  (try wp_auto)
  icases Hl with (⟨%Hln, %mv, %urls, #Hm, #Hurls, %Hplain, #Hlurls⟩ | ⟨%Hln, #Hle⟩)
  rotate_left
  · obtain ⟨rfl, Hne⟩ := Hln
    rcases lerr with lei | _
    · ttl_err Hle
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
  ihave IH : iprop(∃ (j : w64) (u : GoString), "i" ∷ i_ptr ↦ j ∗ "url" ∷ url_ptr ↦ u ∗ "Hr" ∷ r ↦{dq} v ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z mv.RaftAttributes'.PeerURLs'.len⌝) $$ [i url Hr]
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
    (try wp_auto)
    -- `resp, err := leasehttp.TimeToLiveHTTP(cctx, lease.LeaseID(r.ID), r.Keys, lurl, s.peerRt)`
    ihave ⟨%γn, -, #Hhosts⟩ := srvLeaderUrls_hosts _ urls $$ Hlurls
    ihave ⟨%h, %Hh, #Hpa⟩ := Hhosts $$ %u %(List.mem_of_getElem? Hu)
    obtain ⟨Hueq, Hhost⟩ := Hh
    ihave %Hrnn := typedPointsto_not_null $$ Hr
    iStructNamed Hr
    (try wp_auto)
    ihave Hr : r ↦{dq} v $$ [state ID Keys unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hrnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    have hurl : u ++ go!"/leases/internal" = go!"http://" ++ h ++ leaseInternalPath := by
      rw [Hueq]; rfl
    wp_apply (hHttp cctx _ v.ID' v.Keys' (u ++ go!"/leases/internal") h rt _ hurl Hhost (leasehttp.raftProto_leaseProtoOk _)
        (leasehttp.raftProto_ttlProtoOk _)) $$ [] as %hresp %herr Hh
    try (· iframe #)
    (try wp_auto)
    icases Hh with (⟨%Hhn, %c, Hc, %Hcf⟩ | ⟨%Hhn, #Hhe⟩ | ⟨%Hhn, #Hhx⟩)
    · -- `if err == nil { return resp.LeaseTimeToLiveResponse, nil }`
      subst Hhn
      obtain ⟨hufv, t, hh, ht, hhd, hid, hkl⟩ := Hcf
      iunfold EtcdPb.leaseIntRespDecSt at Hc
      icases Hc with ⟨%iv, Hiv, Hopt, -⟩
      rw [ht]
      iunfold EtcdPb.optTtlRespDec at Hopt
      iunfold EtcdPb.leaseTTLRespDecSt at Hopt
      icases Hopt with ⟨%tv, Htv, Hhdr, %Htv, ⟨%ss, Hss, -, Hks⟩, Htu, -⟩
      rw [hhd]
      iunfold EtcdPb.optHdrDec at Hhdr
      iunfold EtcdPb.hdrDecSt at Hhdr
      icases Hhdr with ⟨%hv, Hhv, -, Hhu, -⟩
      ihave %Hhnn := typedPointsto_not_null $$ Hhv
      (try wp_auto)
      wp_for_post
      wp_for_post
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iframe Htok Hetok Hrrd Hr
      ileft
      isplitr
      · ipureintro; rfl
      iexists tv
      iframe Htv
      isplitr
      · ipureintro; exact Hhnn
      isplitr
      · ipureintro; rw [Htv.1, hid]
      isplitl [Hhv Hhu]
      · iexists hv; iframe Hhv; iexists hh.uf; iframe Hhu; ipureintro
        exact (hufv.2 t ht).2 hh hhd
      isplitl [Htu]
      · iexists t.uf; iframe Htu; ipureintro; exact (hufv.2 t ht).1
      iexists ss
      iframe Hss
      iunfold EtcdPb.keysOwn at Hks
      iapply ttlKeys_of_own ss t.keys hkl $$ Hks
    · -- `if errorspkg.Is(err, lease.ErrLeaseNotFound) { return nil, err }`
      obtain ⟨rfl, Hhne⟩ := Hhn
      rcases herr with hei | _
      rotate_left
      · exact absurd rfl Hhne
      (try wp_auto)
      ihave #HT := applyErrIs_tree _ $$ Hhe
      ihave ⟨%SS, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNF)
      wp_apply hIs SS M _ (GoInterface.ok eNF) hpt (HS.2 hpt) $$ [] as %b -
      · iframe #; ipureintro; exact HS.1
      (try wp_auto)
      cases b with
      | true => ttl_err Hhe
      | false =>
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, u
        iframe
        ipureintro; constructor <;> word
    · -- another error, not `ErrLeaseNotFound`: the next URL
      obtain ⟨rfl, Hhne⟩ := Hhn
      rcases herr with hei | _
      rotate_left
      · exact absurd rfl Hhne
      (try wp_auto)
      iunfold leasehttp.notLeaseNotFound at Hhx
      ihave #Hnm := Hhx $$ %eNF HNF
      iunfold errors.noMatchTree at Hnm
      icases Hnm with ⟨%SS, %M, #Htree, %HS, -⟩
      wp_apply hIs SS M _ (GoInterface.ok eNF) hpt HS.2.1 $$ [] as %b ⟨-, -, %Hb⟩
      · iframe #; ipureintro; exact HS.1
      have hb : b = false := by
        cases b
        · rfl
        · exfalso
          obtain ⟨ii, hS, hii⟩ := Hb eNF rfl HNFl.1 Hhne rfl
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
  · -- the URLs are used up: the loop's next round
    (try wp_auto)
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_for_post
    iframe

/-- `leaseTimeToLive.spec`: `wp_proofPeer` under `leasePeersOk`. -/
theorem EtcdServer.leaseTimeToLive.wp_proof
    (hPrim : EtcdServer.leaseTimeToLiveAsPrimary.spec (GF := GF) (hG := hG))
    (hWl : EtcdServer.waitLeader.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hHttp : leasehttp.TimeToLiveHTTP.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hIsC : errors.IsCtxErr.spec (GF := GF) (hG := hG))
    (hIsS : errors.IsStatusErr.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseTimeToLive.spec (GF := GF) (hG := hG) := fun _ =>
  EtcdServer.leaseTimeToLive.wp_proofPeer hPrim hWl hIsL hHttp hReqT hIs hIsC hIsS

end proof

end EtcdGrove
end Perennial
