/-
**The peer mux's assembly vocabulary** (#85, 2026-12-05, h27; `notes/newpeerhandler-assembly.md`): what
`etcdhttp.newPeerHandler`'s composed spec (`Spec/.../etcdhttp/newPeerHandler.lean`, a draft) is written in, and the
facts that discharge its premises at the raft network's protocol. No trusted text: definitions and proved lemmas.
Lean-first (no Rocq counterpart).

* `http.rsLends Rs X` (persistent): the per-request resource `Rs` lends `X` for the request and takes it back (a
  frame, a thread pool's borrow). `http.handlerFor_lend`, `http.handlerOk_lend`, `http.handlerFnFor_lend`: a route
  handler over its own need `X` is one over the mux's common `Rs`; `http.rsLends_frame`, `http.rsLends_refl`.
* `etcdhttp.routeOk H a Rs ps h`: a handler argument `newPeerHandler` checks for `nil` (`leaseHandler`,
  `hashKVHandler`, `downgradeEnabledHandler`): `nil`, or a handler `Handle` accepts that handles, under any
  pattern list, whatever the mux routes to each of its patterns `ps`.
* `etcdhttp.peerMuxAnsOk P`: what the mux itself writes (its `404`/`307`, at Go's bodies) and `http.NotFound` (the
  `/` pattern's `404`), at any request; `etcdhttp.peerMuxAnsOk_raft`: the raft member's protocol admits them.
* `http.exactPat_of_muxRoute`: a request the mux routes to a pattern without a trailing `/` is to that path.
* `etcdhttp.verProtoOk_raft`: the raft member's protocol admits the `/version` handler's answers.
* `etcdhttp.promoteRouteOk H a Rs lg si`: the promote handler `newPeerHandler` builds handles what the mux routes
  to `/members/promote/` (#85 dropped the route: the assembly takes it as an obligation, met by
  `etcdhttp.promoteRouteOk_of_excluded` once the protocol excludes promote requests, or by the handler's proof,
  membership M7); `http.handlerFor_excluded`: a handler of a pattern no request of the protocol matches.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.VersionDefs
public import Proof.net.http.MuxLemmas
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`Rs` lends `X`** (persistent): from the per-request resource `Rs`, a request gets `X`, and gives `X` back
for `Rs` when it is done. A frame (`rsLends_frame`) or a thread pool's borrow (a level of a thread token for the
pool's item, `threadPool.borrowL`/`giveBackL`). -/
def http.rsLends (Rs X : IProp GF) : IProp GF :=
  iprop(□ (Rs ={⊤}=∗ X ∗ (X ={⊤}=∗ Rs)))

instance http.rsLends_persistent (Rs X : IProp GF) : Persistent (http.rsLends Rs X) := by
  unfold http.rsLends; infer_instance

/-- **A handler argument `newPeerHandler` checks for `nil`** (persistent; `leaseHandler`, `hashKVHandler`,
`downgradeEnabledHandler`): `nil`, or a handler `Handle` accepts (`handlerRegOk`) that handles, under any
pattern list, whatever the mux routes to each of its patterns `ps` (the lease handler: `/leases` and
`/leases/internal`). What the constructors' specs give (`EtcdServer.HashKVHandler.spec`,
`EtcdServer.DowngradeEnabledHandler.spec`), at the mux's common `Rs` by `handlerFor_lend`. Replaces the draft's
`optHandlerOk`, which asked a `handlerOk` (a handler of every request) that the route handlers do not give. -/
def etcdhttp.routeOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (ps : List GoString)
    (h : GoInterface) : IProp GF :=
  iprop(⌜h = GoInterface.nil⌝ ∨
    (⌜http.handlerRegOk h⌝ ∗ □ ∀ pats : List GoString, [∗list] p ∈ ps, http.handlerFor H a Rs pats p h))

instance etcdhttp.routeOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (ps : List GoString) (h : GoInterface) : Persistent (etcdhttp.routeOk H a Rs ps h) := by
  unfold etcdhttp.routeOk; infer_instance

/-- **What the peer mux itself writes, at any request** (the premises `mux_handlerOk_spec` and `NotFound.spec`
ask, stated of every request): the mux's `404` at Go's `notFoundBody` (and `http.NotFound`'s, the `/` pattern's),
its `307` at a redirect body, no header or `Location`. Replaces the draft's `peerMuxProtoOk`, which admitted those
statuses at every body: no protocol that constrains a path's bodies (raft's `/members` clause) meets that. (#99 mux,
2026-12-20) The `307` not at `/members/hashkv`: there Go's mux does not redirect (a clean path, and the peer mux registers
no `/members/hashkv/`; `nphMuxInv_handlerOk`, from the mux axiom's narrowed `307` clause), and raft's protocol bounds its
answers' length (`raftRespOk`). -/
def etcdhttp.peerMuxAnsOk (P : http.Proto GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName), ⊢ P.resp R γk (W64 404) http.notFoundBody) ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), http.muxRedirBody w →
    R.path ≠ raftHkvPath → ⊢ P.resp R γk (W64 307) w) ∧
  (∀ R : http.HReq, P.rhdr R []) ∧
  (∀ (R : http.HReq) (loc : GoString), P.rhdr R (http.hdrSet [] go!"Location" loc))

/-- The promote handler's pattern (`peerMemberPromotePrefix`, `peer.go:41`). -/
def etcdhttp.promotePat : GoString := go!"/members/promote/"

/-- **The promote route's obligation** (persistent; #85 7398355843: the promote handler is out of #85's scope): every
promote handler `newPeerHandler` builds (`newPeerMemberPromoteHandler(lg, s)`, read-only, its `lg` and `server` the
mux's, its `cluster` `s.Cluster()`, the server's cluster `cl`: h33, 2026-12-05, ledger) handles what the mux routes to `/members/promote/`, lending `Rs`. Met by `promoteRouteOk_of_excluded` when
the address's protocol admits no request under that pattern (#84's proposed `raftProto.req` clause, which needs the
peer URLs' shape invariant: `notes/newpeerhandler-assembly.md`), or by `peerMemberPromoteHandler.ServeHTTP`'s proof
(membership M7). -/
def etcdhttp.promoteRouteOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg : Loc) (si : GoInterface)
    (cl : Loc) : IProp GF :=
  iprop(□ ∀ (hl : Loc) (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler),
    hl ↦□ hv -∗ ⌜hv.lg' = lg ∧ hv.server' = si ∧ hv.cluster' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl⌝ -∗
    ∀ pats : List GoString,
      http.handlerFor H a Rs pats etcdhttp.promotePat
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler.ty) #hl))

instance etcdhttp.promoteRouteOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg : Loc)
    (si : GoInterface) (cl : Loc) : Persistent (etcdhttp.promoteRouteOk H a Rs lg si cl) := by
  unfold etcdhttp.promoteRouteOk; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `Rs` lends itself. -/
theorem http.rsLends_refl (Rs : IProp GF) : ⊢ http.rsLends Rs Rs := by
  unfold http.rsLends
  iintro !> HRs
  imodintro
  iframe HRs
  iintro HRs
  imodintro
  iexact HRs

/-- `X ∗ Y` lends `X` (the rest is framed). -/
theorem http.rsLends_frame (X Y : IProp GF) : ⊢ http.rsLends iprop(X ∗ Y) X := by
  unfold http.rsLends
  iintro !> ⟨HX, HY⟩
  imodintro
  iframe HX
  iintro HX
  imodintro
  iframe HX HY

/-- **A route handler over its own need, over the mux's common resource**: a handler of what is routed to
`pat`, lending `X`, is one lending `Rs` when `Rs` lends `X`. -/
theorem http.handlerFor_lend (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    http.rsLends Rs X ⊢ http.handlerFor H a X pats pat h -∗ http.handlerFor H a Rs pats pat h := by
  unfold http.handlerFor http.rsLends
  iintro #HL ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply fupd_wp
  imod HL $$ HRs with ⟨HX, Hback⟩
  imodintro
  iapply wp_fupd
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HX]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HX
  iintro %v ⟨HX, Hd⟩
  imod Hback $$ HX with HRs
  imodintro
  iframe HRs Hd

/-- The same, for a handler of every request (the raft handler). -/
theorem http.handlerOk_lend (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF) (h : GoInterface) :
    http.rsLends Rs X ⊢ http.handlerOk H a X h -∗ http.handlerOk H a Rs h := by
  unfold http.handlerOk http.rsLends
  iintro #HL ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply fupd_wp
  imod HL $$ HRs with ⟨HX, Hback⟩
  imodintro
  iapply wp_fupd
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HX]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HX
  iintro %v ⟨HX, Hd⟩
  imod Hback $$ HX with HRs
  imodintro
  iframe HRs Hd

/-- The same, for a function registered by `HandleFunc` (the `/version` handler). -/
theorem http.handlerFnFor_lend (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    http.rsLends Rs X ⊢ http.handlerFnFor H a X pats pat f -∗ http.handlerFnFor H a Rs pats pat f := by
  unfold http.handlerFnFor http.rsLends
  iintro #HL #Hs
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply fupd_wp
  imod HL $$ HRs with ⟨HX, Hback⟩
  imodintro
  iapply wp_fupd
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HX]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HX
  iintro %v ⟨HX, Hd⟩
  imod Hback $$ HX with HRs
  imodintro
  iframe HRs Hd

/-- **A request the mux routes to a pattern without a trailing `/` is to that path** (the generic form of
`dgPath_of_muxRoute`, `hkvPath_of_muxRoute`, `etcdhttp.verPath_of_muxRoute`; the lease handler's two patterns). -/
theorem http.exactPat_of_muxRoute (pats : List GoString) (R : http.HReq) (pat : GoString)
    (hl : pat.getLast? ≠ some (W8 47)) (h : http.muxRoute pats R = some pat) : R.path = pat := by
  have hm := route_matches pats R.path pat (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

/-- **The raft member's protocol admits what the peer mux itself writes**: Go's `404` and redirect bodies are
not JSON arrays (`membersBodyOk_notFound`, `membersElemsOk_redir`, ...), so even at `GET /members` they meet
raft's `/members` clause (nor JSON objects, so they meet its `/version` clause); neither status is `200`, `403` or `410`; no header but `Location`. -/
theorem etcdhttp.peerMuxAnsOk_raft (Rh : RaftHttp GF) (hlans : Rh.γn.N.lans) : etcdhttp.peerMuxAnsOk (raftProto Rh) := by
  refine ⟨fun R γk => ?_, fun R γk w hw hn => ?_, fun _ => verHdrOk_nil,
    fun _ loc => verHdrOk_set _ _ _ (by decide) verHdrOk_nil⟩
  · iapply raftProto_resp_of' <;> first | decide |
      exact fun _ => ⟨membersBodyOk_notFound, membersElemsOk_notFound⟩ | exact fun _ => http.notFoundBody_len |
      exact fun _ => versionsBodyOk_notFound | exact fun _ _ => hlans
  · iapply raftProto_resp_of' <;> first | decide |
      exact fun _ => ⟨membersBodyOk_redir w hw, membersElemsOk_redir w hw⟩ | exact fun hp => absurd hp hn |
      exact fun _ => versionsBodyOk_redir w hw | exact raftLeaseAns_of_ne _ _ _ (by decide) (by decide)

/-- **The raft member's protocol admits the `/version` handler's answers** (as `dgProtoOk_raft`): at `verPath`
(neither `/raft`, the snapshot path, `/members`, `/leases/internal` nor under the stream prefix) every status but
`403`, `410` is admitted at a `version.versionsBodyOk` body (raft's `/version` clause, `raftVersionPath`), and the handler's headers carry no `X-Server-Version`. -/
theorem etcdhttp.verProtoOk_raft (Rh : RaftHttp GF) : etcdhttp.verProtoOk (raftProto Rh) := by
  refine ⟨fun R γk st w hp hst hw => ?_, fun R hs hp hk => ?_⟩
  · have h403 : st ≠ W64 403 := by
      intro h; subst h; simp at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp at hst
    refine raftProto_resp_intro' Rh R γk st w ?_
      (fun h => absurd (hp.symm.trans h.2) (by unfold leaseInternalPath etcdhttp.verPath; decide))
      (fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath etcdhttp.verPath; decide)) ?_
    · skip
      refine ⟨fun _ => h403, h410, fun hm => ?_, fun hm => ?_,
        fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath etcdhttp.verPath; decide), fun _ => hw⟩
      · exfalso
        have h2 := hm.2
        rw [hp] at h2
        revert h2; unfold membersPath etcdhttp.verPath; decide
      · exfalso
        have h2 := hm.2.1
        rw [hp] at h2
        revert h2; unfold leaseInternalPath etcdhttp.verPath; decide
    · iintro %h
      exfalso
      have h2 := h.2
      rw [hp] at h2
      revert h2; unfold streamPfx etcdhttp.verPath; decide
  · show verHdrOk hs
    left
    apply hdrGet_absent
    intro kv hkv heq
    have h1 := hk kv hkv
    rw [heq] at h1
    revert h1; decide

/-- **A handler of a pattern no request of the protocol matches** (vacuous): if the protocol's `req` excludes every
request to `a` whose path `pat` matches, any handler value handles what the mux routes to `pat`. -/
theorem http.handlerFor_excluded (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (hi : GoInterfaceOk)
    (hx : ∀ (R : http.HReq) (γk : GName), R.host = a → http.patMatches pat R.path = true →
      (H.proto a).req R γk ⊢ False) :
    ⊢ http.handlerFor H a Rs pats pat (GoInterface.ok hi) := by
  unfold http.handlerFor
  iexists hi
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd - %Hr #Hreq
  iexfalso
  iapply (hx R γk Hr.1 (route_matches pats R.path pat (http.route_of_muxRoute Hr.2)))
  iexact Hreq

/-- **The promote route, from a protocol that admits no promote request**. -/
theorem etcdhttp.promoteRouteOk_of_excluded (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg : Loc)
    (si : GoInterface) (cl : Loc)
    (hx : ∀ (R : http.HReq) (γk : GName), R.host = a → http.patMatches etcdhttp.promotePat R.path = true →
      (H.proto a).req R γk ⊢ False) :
    ⊢ etcdhttp.promoteRouteOk H a Rs lg si cl := by
  unfold etcdhttp.promoteRouteOk
  iintro !> %hl %hv - - %pats
  iapply (http.handlerFor_excluded H a Rs pats etcdhttp.promotePat _ hx)

/-- **The promote route at the raft network** (peer-exclusion, 2026-12-12): `raftProto.req` carries
`raftNoPromote`, so no request of the protocol matches `/members/promote/`, discharging `promoteRouteOk`
without any axiom on `peerMemberPromoteHandler.ServeHTTP`. -/
theorem etcdhttp.promoteRouteOk_raft (Rh : RaftHttp GF) (a : GoString) (Rs : IProp GF) (lg : Loc)
    (si : GoInterface) (cl : Loc) :
    ⊢ etcdhttp.promoteRouteOk (raftHttpNet Rh) a Rs lg si cl := by
  apply etcdhttp.promoteRouteOk_of_excluded
  intro R γk _ hm
  have hpre : go!"/members/promote/" <+: R.path := by
    unfold http.patMatches etcdhttp.promotePat at hm
    rw [ite_eq_left_of_eq_true _ _ (by decide)] at hm
    exact List.isPrefixOf_iff_prefix.1 hm
  simp only [raftHttpNet]
  iintro Hreq
  ihave %hnp := raftProto_req_noPromote Rh R γk $$ Hreq
  exact absurd hpre hnp

end lemmas

end EtcdGrove
end Perennial
