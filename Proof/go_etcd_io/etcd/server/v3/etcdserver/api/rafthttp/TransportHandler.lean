/-
**`Transport.Handler`** (rafthttp stage 6c; restated over the transport's state in 6d): the mux of
the pipeline, stream, snapshot and prober handlers, a handler of the member's address for the raft
protocol, lending each invocation an `R` (its `Process`) and a reader's token of the transport's
lock (its `Get`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportInv
public import Proof.net.http.Axioms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newPipelineHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newStreamHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newSnapshotHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__Get
public import Spec.github_com.xiang90.probing.NewHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addRemoteFromRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.pipelineHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.streamHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotHandler__ServeHTTP

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

/-! ## Routing -/

/-- The pattern a path is routed to matches it. -/
theorem http.route_matches (pats : List GoString) (p pat : GoString)
    (h : http.route pats p = some pat) : http.patMatches pat p = true := by
  unfold http.route at h
  suffices H : ∀ (l : List GoString) (acc : Option GoString),
      (∀ x, acc = some x → http.patMatches x p = true) →
      (∀ x ∈ l, http.patMatches x p = true) →
      ∀ x, l.foldl (fun best q => match best with
        | none => some q
        | some b => if b.length < q.length then some q else some b) acc = some x →
        http.patMatches x p = true by
    exact H _ none (by simp) (fun x hx => (List.mem_filter.1 hx).2) pat h
  intro l
  induction l with
  | nil => intro acc hacc _ x hx; exact hacc x hx
  | cons q l ih =>
    intro acc hacc hl x hx
    simp only [List.foldl_cons] at hx
    refine ih _ ?_ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
    intro y hy
    cases acc with
    | none => simp at hy; subst hy; exact hl q (List.mem_cons_self ..)
    | some b =>
      simp only at hy
      split at hy
      · simp at hy; subst hy; exact hl q (List.mem_cons_self ..)
      · simp at hy; subst hy; exact hacc b rfl

/-- A path routed to `/raft` is `/raft`. -/
theorem http.route_raft (pats : List GoString) (p : GoString)
    (h : http.route pats p = some go!"/raft") : p = go!"/raft" := by
  have := http.route_matches _ _ _ h
  simp [http.patMatches] at this
  exact this.symm

/-- A path routed to the prober's is the prober's. -/
theorem http.route_probing (pats : List GoString) (p : GoString)
    (h : http.route pats p = some probingPath) : p = probingPath := by
  have := http.route_matches _ _ _ h
  simp [http.patMatches, probingPath] at this
  exact this.symm

/-- A path routed to the stream prefix is not the prober's. -/
theorem http.route_stream (pats : List GoString) (p : GoString)
    (h : http.route pats p = some go!"/raft/stream/") : p ≠ probingPath := by
  have := http.route_matches _ _ _ h
  intro hp
  subst hp
  revert this
  decide

/-- A path routed to the stream prefix is under it (http-boundary-fix, 2026-11-14). -/
theorem http.route_stream_pfx (pats : List GoString) (p : GoString)
    (h : http.route pats p = some go!"/raft/stream/") : streamPfx <+: p := by
  have := http.route_matches _ _ _ h
  simp only [http.patMatches] at this
  rw [if_pos (by decide)] at this
  exact List.isPrefixOf_iff_prefix.1 this

/-- A path routed to the stream prefix is not the snapshot's (D42, stage 7b). -/
theorem http.route_stream_snap (pats : List GoString) (p : GoString)
    (h : http.route pats p = some go!"/raft/stream/") : p ≠ snapPath := by
  have := http.route_matches _ _ _ h
  intro hp
  subst hp
  revert this
  decide

/-- A path routed to the snapshot path is the snapshot path (stage 7e). -/
theorem http.route_snap (pats : List GoString) (p : GoString)
    (h : http.route pats p = some snapPath) : p = snapPath := by
  have := http.route_matches _ _ _ h
  simp [http.patMatches, snapPath] at this
  exact this.symm

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- **`addRemoteFromRequest` of the transport `t` of member `lid` returns** on a request from
another member (persistent; the handlers' premise, `trAddRemoteReq_of_frozen`: in a static
cluster, the request's sender is a peer). -/
def trAddRemoteReq (Rh : RaftHttp GF) (t : Loc) (lid : w64) : IProp GF :=
  iprop(□ ∀ (r : Loc) (R' : http.HReq) (rd : GoInterface),
    {{ http.reqAt r R' rd ∗ ⌜fromOkAt Rh lid R'.hdr⌝ }}
      (App (App (Val (@! rafthttp.addRemoteFromRequest))
        (Val #(interface.mkOk (go.GoType.PointerType rafthttp.Transport.ty) #t))) (Val #r))
    {{ RET #(); True }})

instance trAddRemoteReq_persistent (Rh : RaftHttp GF) (t : Loc) (lid : w64) :
    Persistent (trAddRemoteReq Rh t lid) := by
  unfold trAddRemoteReq; infer_instance

/-- **`AddRemote` of the transport `t` of member `lid` returns** for another member and its peer
URLs (persistent; the stream handler's premise, as `trAddRemoteReq`; D22 J-T, W8: the URLs the
request's `X-PeerURLs` gives). -/
def trAddRemote (Rh : RaftHttp GF) (t : Loc) (lid : w64) : IProp GF :=
  iprop(□ ∀ (pid : w64) (sl : GoSlice) (us : List GoString),
    {{ sl ↦* us ∗ ⌜Rh.member pid ∧ pid ≠ lid ∧ peerURLsOk Rh pid us⌝ }}
    (App (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"AddRemote"))
      (Val #pid)) (Val #sl))
    {{ RET #(); True }})

instance trAddRemote_persistent (Rh : RaftHttp GF) (t : Loc) (lid : w64) :
    Persistent (trAddRemote Rh t lid) := by
  unfold trAddRemote; infer_instance

/-- **After the freeze, the handlers' `AddRemote` returns** (D40): every other member is among
the ids `AddPeer` was called for (the caller's premise: a static cluster's members all added as
peers before the transport is given up), so `AddRemote` of one does nothing
(`AddRemote_frozen`). -/
theorem trAddRemote_of_frozen (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName)
    (R : IProp GF) (γs γr : GName) (rs : trIds)
    (Hcov : ∀ f, Rh.member f → f ≠ lid → f ∈ rs) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) -∗
      trRemotesFrozen γr rs -∗ trAddRemote Rh t lid := by
  iintro #Hpkg #Hgd #Hfr
  iunfold trAddRemote
  iintro !> %pid %sl %us %Φ !> ⟨Hsl, %Hp⟩ HΦ
  iapply (rafthttp.Transport.AddRemote_frozen Rh t lid γd R γs γr rs pid sl (DFrac.own 1) us
    (Hcov pid Hp.1 Hp.2.1)) $$ [Hsl]
  · iframe #; iframe Hsl
  iintro !> -
  iapply HΦ; itrivial

/-- **On a live transport, the handlers' `AddRemote` returns** (D22 J-T, W8): every other member
is one of the ids `L` a remote may be started for, so `AddRemote` of one with its peer URLs (the
protocol's `X-PeerURLs`) does nothing, or starts its remote (`AddRemote_core`: a sender that is no
peer, between the snapshot path's `RemoveAllPeers` and its `AddPeer`s). (Until J8a-7, 2026-11-01,
also the transport opened, D22 J-T's.) -/
theorem trAddRemote_of_state
    (hNewURLs : types.NewURLs.spec (GF := GF) (hG := hG))
    (hStartRemote : rafthttp.startRemote.spec (GF := GF) (hG := hG))
    (hIDStringPtr : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZStrings : zap.Strings.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName)
    (R : IProp GF) (γs γr : GName) (L : List w64)
    (Hcov : ∀ f, Rh.member f → f ≠ lid → f ∈ L) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      trFixed Rh t lid γd R -∗ trStopInv Rh R γs L -∗
      sync.isRWMutexGuard (t.[rafthttp.Transport, go!"mu"]) (trLockP Rh t lid γd R γs γr) -∗
      trAddRemote Rh t lid := by
  iintro #Hpkg #Hfix #Hst #Hgd
  iunfold trAddRemote
  iintro !> %pid %sl %us %Φ !> ⟨Hsl, %Hp⟩ HΦ
  obtain ⟨Hm, Hne, Hne', Hpl, Hown⟩ := Hp
  iapply (rafthttp.Transport.AddRemote_core hNewURLs hStartRemote hIDStringPtr hInfo hZString
    hZStrings Rh t lid γd R γs γr L pid sl (DFrac.own 1) us Hne' Hpl Hown (Ne.symm Hne) Hm
    (Hcov pid Hm Hne)) $$ [Hsl]
  · iframe #; iframe Hsl
  iintro !> -
  iapply HΦ; itrivial

/-- **`addRemoteFromRequest` of the transport returns** on a request from another member, given
its `AddRemote` does. -/
theorem trAddRemoteReq_of (hARR : rafthttp.addRemoteFromRequest.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      trAddRemote Rh t lid -∗ trAddRemoteReq Rh t lid := by
  iintro #Hpkg #HAR
  iunfold trAddRemote at HAR
  iunfold trAddRemoteReq
  iintro !> %r %R' %rd %Φ !> ⟨HR, %Hf⟩ HΦ
  iapply (hARR Rh lid ⟨go.GoType.PointerType rafthttp.Transport.ty, #t⟩ r R' rd) $$ [HR]
  · iframe; iframe #; ipureintro; exact Hf
  iexact HΦ

/-- A raft of `netRaftOk` borrowing `R` borrows `R ∗ T` too. -/
theorem netRaftOk_frame (γn : NetNames GF) (id : w64) (γd : GName) (R T : IProp GF)
    (r : GoInterface) : netRaftOk γn id γd R r ⊢ netRaftOk γn id γd iprop(R ∗ T) r := by
  iintro #H
  iunfold netRaftOk at H
  icases H with ⟨%ri, %Hri, #HP, #HI, #HU, #HS⟩
  iunfold netRaftOk
  iexists ri
  iframe #
  isplitr
  · ipureintro; exact Hri
  iintro !> %ctx %cd %ml %Φ !> ⟨Hc, ⟨HR, HT⟩, Hrv⟩ HΦ
  iapply HP $$ [$Hc $HR $Hrv]
  inext
  iintro %err ⟨He, HR⟩
  iapply HΦ
  iframe

/-- **A pipeline handler is a handler of what is routed to `/raft`.** -/
theorem pipe_handlerFor (hServe : rafthttp.pipelineHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (a : GoString) (γd : GName) (Rs : IProp GF) (hl : Loc)
    (pats : List GoString) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      pipeHandlerOk Rh a γd Rs hl -∗
      http.handlerFor (raftHttpNet Rh) a Rs pats go!"/raft"
        (interface.mkOk (go.GoType.PointerType rafthttp.pipelineHandler.ty) #hl) := by
  iintro #Hpkg #Hh
  unfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq0 Htk Hbody Hw Hhd %Hfl HRs
  ihave #Hreq : (raftProto Rh).req R γk $$ []
  · rw [show (raftProto Rh).req R γk = ((raftHttpNet Rh).proto a).req R γk from rfl]
    iexact Hreq0
  ihave Hbody := http.reqBody_fixed (raftHttpNet Rh) a R γk rd (fun h => by
    simp only [raftHttpNet, raftProto, snapStreamed] at h
    rw [http.route_raft _ _ (http.route_of_muxRoute Hr.2)] at h
    exact absurd h.2.1 (by decide)) $$ Hbody
  iapply (hServe Rh a γd Rs hl wi r R γk rd Hr.1 (http.route_raft _ _ (http.route_of_muxRoute Hr.2))) $$ Hpkg Hh Hra Hreq Htk
    Hbody Hw Hhd %Hfl HRs

/-- **A stream handler is a handler of what is routed to the stream prefix.** -/
theorem stream_handlerFor (hServe : rafthttp.streamHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (a : GoString) (γd : GName) (Rs : IProp GF) (hl : Loc)
    (pats : List GoString) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      streamHandlerOk Rh a γd Rs hl -∗
      http.handlerFor (raftHttpNet Rh) a Rs pats go!"/raft/stream/"
        (interface.mkOk (go.GoType.PointerType rafthttp.streamHandler.ty) #hl) := by
  iintro #Hpkg #Hh
  unfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq0 Htk Hbody Hw Hhd %Hfl HRs
  ihave #Hreq : (raftProto Rh).req R γk $$ []
  · rw [show (raftProto Rh).req R γk = ((raftHttpNet Rh).proto a).req R γk from rfl]
    iexact Hreq0
  ihave Hbody := http.reqBody_fixed (raftHttpNet Rh) a R γk rd (fun h => by
    simp only [raftHttpNet, raftProto, snapStreamed] at h
    exact http.route_stream_snap _ _ (http.route_of_muxRoute Hr.2) h.2.1) $$ Hbody
  iapply (hServe Rh a γd Rs hl wi r R γk rd Hr.1 (http.route_stream_pfx _ _ (http.route_of_muxRoute Hr.2))) $$ Hpkg Hh Hra Hreq
    Htk Hbody Hw Hhd %Hfl HRs

/-- **A snapshot handler is a handler of what is routed to the snapshot path** (stage 7e). -/
theorem snap_handlerFor (hServe : rafthttp.snapshotHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (Rh : RaftHttp GF) (a : GoString) (γd : GName) (Rs : IProp GF) (hl : Loc)
    (pats : List GoString) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      snapHandlerOk Rh a γd Rs hl -∗
      http.handlerFor (raftHttpNet Rh) a Rs pats snapPath
        (interface.mkOk (go.GoType.PointerType rafthttp.snapshotHandler.ty) #hl) := by
  iintro #Hpkg #Hh
  unfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq0 Htk Hbody Hw Hhd %Hfl HRs
  ihave #Hreq : (raftProto Rh).req R γk $$ []
  · rw [show (raftProto Rh).req R γk = ((raftHttpNet Rh).proto a).req R γk from rfl]
    iexact Hreq0
  iapply (hServe Rh a γd Rs hl wi r R γk rd Hr.1 (http.route_snap _ _ (http.route_of_muxRoute Hr.2))) $$ Hpkg Hh Hra Hreq Htk
    Hbody Hw Hhd HRs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **`t.Handler()`** of a started transport of the member `lid` owning `a` (`trFixed`), with its
snapshotter and directory, and its `addRemoteFromRequest` and `AddRemote` returning (premises until
6d): a handler of `a` for the
raft protocol, lending each invocation an `R` and a reader's token of the transport's lock. -/
theorem rafthttp.Transport.Handler_core
    (hNPH : rafthttp.newPipelineHandler.spec (GF := GF) (hG := hG))
    (hNSH : rafthttp.newStreamHandler.spec (GF := GF) (hG := hG))
    (hNSnH : rafthttp.newSnapshotHandler.spec (GF := GF) (hG := hG))
    (hNewHandler : probing.NewHandler.spec (GF := GF) (hG := hG))
    (hGet : rafthttp.Transport.Get.spec (GF := GF) (hG := hG))
    (hPServe : rafthttp.pipelineHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (hSServe : rafthttp.streamHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (hSnServe : rafthttp.snapshotHandler.ServeHTTP.spec (GF := GF) (hG := hG))
    (hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (Rh : RaftHttp GF) (t : Loc) (lid : w64) (γd : GName) (R : IProp GF) (γs γr : GName)
    (a : GoString) (ss : Loc) (sd : GoString) (Rm : w64 → IProp GF) (Hown : Rh.owner a = lid)
    (lr : Bool) (hnf : lr = false → raftNfVac Rh)
    (hmf : lr = true → http.mux_handlerFor_spec (raftHttpNet Rh)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
        trFixed Rh t lid γd R ∗
        t.[rafthttp.Transport, go!"Snapshotter"] ↦□ ss ∗ snap.isSnapshotter ss sd ∗
        snapDirInvH sd γd Rh.γn.N.img Rm ∗
        trAddRemoteReq Rh t lid ∗ trAddRemote Rh t lid }}
      (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Handler")) (Val #()))
    {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
        (bif lr then http.handlerFor (raftHttpNet Rh) a iprop(R ∗ trReadTok Rh t lid γd R γs γr)
          [go!"/", go!"/leases"] go!"/" h
        else http.handlerOk (raftHttpNet Rh) a iprop(R ∗ trReadTok Rh t lid γd R γs γr) h) }} := by
  wp_start as ⟨#Htr, #Hssf, #Hss, #Hdir, #Harr, #HAddR⟩
  ihave #Htr' := Htr
  iunfold trFixed at Htr'
  icases Htr' with ⟨%lg, %ls, %ss0, %turls, %tuvs, %cid, %r, %ec, %srt, %prt, %drf, %ppr, %spr,
    #Hlg, #Hlgz, #Hlid, #HtURLs, #Htuvs, #Hcid, #Hr, #Hraft, #Hec, #Hsrt, #Hsrtok, #Hprt, #Hprtok,
    #Hdrf, #Hls, %Hlsnn, #Hss0, %Hssnn, #HssI, #Hppr, #Hspr, #Hreg, #Hpreg, #HPfx, %HmemU, #HrPool⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  obtain ⟨Hmem, Hturls⟩ := HmemU
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, #HRP, #HPP, -, #HSP, -⟩
  ihave #HraftRs := netRaftOk_frame Rh.γn lid γd R (trReadTok Rh t lid γd R γs γr) r $$ Hraft
  wp_alloc_auto
  wp_auto
  wp_apply hNPH Rh a γd iprop(R ∗ trReadTok Rh t lid γd R γs γr) t r cid lg lid Hown $$ []
    as %hp ⟨%hpl, %Hhp, #Hhpok⟩
  · iunfold trAddRemoteReq at Harr
    iframe #
  (try wp_auto)
  wp_apply hNSH Rh a γd iprop(R ∗ trReadTok Rh t lid γd R γs γr) t
    ⟨go.GoType.PointerType rafthttp.Transport.ty, #t⟩ r lid cid lg Hown $$ []
    as %hs ⟨%hsl, %Hhs, #Hhsok⟩
  · iunfold trAddRemote at HAddR
    iframe #
    iintro !> %pid %Φ' !> ⟨HR, Htok⟩ HΦ'
    wp_apply hGet Rh t lid γd R γs γr pid $$ [$Htok] as %pi ⟨Htok, Hpi⟩
    iapply HΦ'
    iframe
    icases Hpi with (%Hn | ⟨%p, %Hp, #Hpok⟩)
    · ileft; ipureintro; exact Hn
    · iright; iexists p
      isplitr
      · ipureintro; exact Hp
      iapply peerStreams_of_peerOk $$ Hpok
  (try wp_auto)
  wp_apply hNSnH Rh a γd iprop(R ∗ trReadTok Rh t lid γd R γs γr) t r ss sd cid lg lid Rm Hown
    $$ [] as %hsn ⟨%hsnl, %Hhsn, #Hsnok⟩
  · iunfold trAddRemoteReq at Harr
    iframe #
  (try wp_auto)
  have hNSM := http.NewServeMux_ok (GF := GF)
  have hHdl := http.Handle_ok (GF := GF)
  unfold http.NewServeMux_spec at hNSM
  unfold http.Handle_spec at hHdl
  wp_apply hNSM as %m Hm
  (try wp_auto)
  wp_apply hHdl $$ [$Hm] as Hm
  · ipureintro; refine ⟨by unfold http.litPathPat; decide, by rw [Hhp]; exact http.handlerRegOk_ptr _ _, by simp⟩
  (try wp_auto)
  wp_apply hHdl $$ [$Hm] as Hm
  · ipureintro; refine ⟨by unfold http.litPathPat; decide, by rw [Hhs]; exact http.handlerRegOk_ptr _ _, by simp⟩
  (try wp_auto)
  wp_apply hHdl $$ [$Hm] as Hm
  · ipureintro
    refine ⟨by unfold http.litPathPat; (try simp only [snapPath]); decide, by rw [Hhsn]; exact http.handlerRegOk_ptr _ _, by simp [snapPath]⟩
  (try wp_auto)
  ihave #Hpbi : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  wp_apply hNewHandler as %hpr ⟨%Hprreg, #Hprok⟩
  (try wp_auto)
  wp_apply hHdl $$ [$Hm] as Hm
  · ipureintro
    refine ⟨by unfold http.litPathPat; (try simp only [probingPath]); decide, Hprreg, by simp [snapPath, probingPath]⟩
  (try wp_auto)
  subst Hhp Hhs Hhsn
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ _
  cases lr with
  | false =>
    rw [cond_false]
    ihave Hmux := http.mux_handlerOk_ok (raftHttpNet Rh) hmux m _ a
      iprop(R ∗ trReadTok Rh t lid γd R γs γr) $$ Hm
    iapply Hmux
    · -- each registered handler handles what is routed to it
      simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply pipe_handlerFor hPServe $$ Hpkg Hhpok
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply stream_handlerFor hSServe $$ Hpkg Hhsok
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · ihave #Hsnf := snap_handlerFor hSnServe Rh a γd _ hsnl
          [go!"/raft", go!"/raft/stream/", go!"/raft/snapshot", go!"/raft/probing"] $$ Hpkg Hsnok
        iunfold snapPath at Hsnf
        iapply Hsnf
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply Hprok
        · iintro !> %R' %γk %w %Hr
          rw [show (raftHttpNet Rh).proto a = raftProto Rh from rfl]
          iapply raftProto_resp_probing Rh R' γk _ w (http.route_probing _ _ Hr.2) (by decide)
        · ipureintro
          intro R' _
          exact verHdrOk_nil
      iapply BigSepL.bigSepL_nil.2
      itrivial
    · -- the mux's own `404` and `307`
      iintro !> %R' %γk %w %_ -
      rw [show (raftHttpNet Rh).proto a = raftProto Rh from rfl]
      isplitr
      · iintro %hw
        subst hw
        iapply raftProto_resp_of_nf' <;> first | decide | exact fun _ => hnf rfl |
          exact fun _ => ⟨membersBodyOk_notFound, membersElemsOk_notFound⟩
      · iintro %hw
        iapply raftProto_resp_of' <;> first | decide | exact fun _ => ⟨membersBodyOk_redir w hw, membersElemsOk_redir w hw⟩
    · ipureintro
      intro R' loc _
      exact ⟨verHdrOk_nil, verHdrOk_set _ _ _ (by decide) verHdrOk_nil⟩
  | true =>
    rw [cond_true]
    ihave Hmux := hmf rfl hmux m _ a
      iprop(R ∗ trReadTok Rh t lid γd R γs γr) [go!"/", go!"/leases"] go!"/" $$ Hm
    iapply Hmux
    · -- each registered handler handles what is routed to it
      simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply pipe_handlerFor hPServe $$ Hpkg Hhpok
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply stream_handlerFor hSServe $$ Hpkg Hhsok
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · ihave #Hsnf := snap_handlerFor hSnServe Rh a γd _ hsnl
          [go!"/raft", go!"/raft/stream/", go!"/raft/snapshot", go!"/raft/probing"] $$ Hpkg Hsnok
        iunfold snapPath at Hsnf
        iapply Hsnf
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply Hprok
        · iintro !> %R' %γk %w %Hr
          rw [show (raftHttpNet Rh).proto a = raftProto Rh from rfl]
          iapply raftProto_resp_probing Rh R' γk _ w (http.route_probing _ _ Hr.2) (by decide)
        · ipureintro
          intro R' _
          exact verHdrOk_nil
      iapply BigSepL.bigSepL_nil.2
      itrivial
    · -- the mux's own `404` and `307`, never at `/leases` (the outer mux routes it to `/leases`)
      iintro !> %R' %γk %w %Hr0 %_ -
      have hne : R'.path ≠ go!"/leases" := by
        intro hp
        have h0 := http.route_of_muxRoute Hr0
        rw [hp] at h0
        revert h0
        decide
      rw [show (raftHttpNet Rh).proto a = raftProto Rh from rfl]
      isplitr
      · iintro %hw
        subst hw
        iapply raftProto_resp_of_nf' <;> first | decide | exact fun h => absurd h.2.1 hne |
          exact fun _ => ⟨membersBodyOk_notFound, membersElemsOk_notFound⟩
      · iintro %hw
        iapply raftProto_resp_of' <;> first | decide | exact fun _ => ⟨membersBodyOk_redir w hw, membersElemsOk_redir w hw⟩
    · ipureintro
      intro R' loc _ _
      exact ⟨verHdrOk_nil, verHdrOk_set _ _ _ (by decide) verHdrOk_nil⟩
  done

end proof

end EtcdGrove
end Perennial
