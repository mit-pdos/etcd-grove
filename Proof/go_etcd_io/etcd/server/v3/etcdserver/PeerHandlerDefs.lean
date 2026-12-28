/-
**The server's peer handlers' vocabulary** (#85, 2026-12-04, for `etcdhttp.newPeerHandler`): what the
downgrade handler (`downgradeEnabledHandler`, `server.go:657-693`) needs of its server and of the
address's protocol, and the facts its proof uses. No trusted text: definitions and proved lemmas.

* `protoAdmitsAt P p sts keys`: the protocol `P` admits, at a request to the path `p`, every status
  of `sts` with any body, and every header list whose keys are among `keys` (canonicalized, as `Set`
  stores them). Narrowed to the handler's path (the draft `etcdhttp.protoAdmits` admits them at any
  request, which `raftProto` does not: a `GET` under the stream prefix must answer a stream's `200`).
* `dgProtoOk P`: what the downgrade handler writes at `/downgrade/enabled`: `405` (`Allow`), `500`,
  `200`, and the headers `Allow`, `X-Etcd-Cluster-ID`, `Content-Type`; `dgProtoOk_raft`: the raft
  member's protocol (`raftProto`) admits it.
* `dgSrvOk s γr F`, `dgHandlerOk s γr F h`: the server's fields the handler reads (its cluster, the
  configuration's tick fields, the read loop), and the handler `h` of the server `s`.
* `readErrIs_isArg`: a read loop's error is one `fmt` formats by its `Error()` (the handler's
  `fmt.Sprintf("failed linearized read: %v", err)`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
public import Proof.errors.ErrorStringOk
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A protocol admits a handler's answers at the path `p`**: every status of `sts` with any body,
and every header list whose (canonical) keys are among `keys`'s, at a request to `p`. -/
def protoAdmitsAt (P : http.Proto GF) (p : GoString) (sts : List w64) (keys : List GoString) :
    Prop :=
  (∀ (R : http.HReq) (γk : GName) (st : w64) (w : List w8), R.path = p → st ∈ sts →
    ⊢ P.resp R γk st w) ∧
  ∀ (R : http.HReq) (hs : List (GoString × GoString)), R.path = p →
    (∀ kv ∈ hs, kv.1 ∈ keys.map http.canonKey) → P.rhdr R hs

/-- The downgrade handler's path (`DowngradeEnabledPath`'s value, `server.go:112`). -/
def dgPath : GoString := go!"/downgrade/enabled"

/-- **What the downgrade handler writes** (`downgradeEnabledHandler.ServeHTTP`) at its path: `405`
with `Allow` (not a `GET`), `500` (the linearizable read failed), `200` (`true`/`false`,
`Content-Type`), each with `X-Etcd-Cluster-ID` once set. -/
def dgProtoOk (P : http.Proto GF) : Prop :=
  protoAdmitsAt P dgPath [W64 405, W64 500, W64 200]
    [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"]

/-- **The server's fields the downgrade handler reads** (persistent): its cluster `cl` (read-only,
`isRaftCluster`, its id `cid`), the configuration's `ElectionTicks` and `TickMs` (`ReqTimeout`), and
the read loop (`isReadNotify`, of the read side's state function `F`). -/
def dgSrvOk (s : Loc) (γr : ReadNames) (F : List EntryModel → KVState) : IProp GF :=
  iprop(∃ (cl : Loc) (cid et tm : w64) (r : Loc),
    srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl ∗ membership.clusterCid cl cid ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗
    srvReadAddr s ↦□ r ∗ isReadNotify r γr F)

instance dgSrvOk_persistent (s : Loc) (γr : ReadNames) (F : List EntryModel → KVState) :
    Persistent (dgSrvOk (GF := GF) s γr F) := by
  unfold dgSrvOk; infer_instance

/-- **A downgrade handler `h` of the server `s`** (persistent; what `s.DowngradeEnabledHandler()`
builds): read-only, its `server` `s` and its `cluster` the server's cluster (as an `api.Cluster`). -/
def dgHandlerOk (s : Loc) (γr : ReadNames) (F : List EntryModel → KVState) (h : Loc) : IProp GF :=
  iprop(∃ (hv : downgradeEnabledHandler) (cl : Loc), h ↦□ hv ∗ srvClusterAddr s ↦□ cl ∗
    ⌜hv.server' = s ∧ hv.cluster' = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl⌝ ∗
    dgSrvOk s γr F)

instance dgHandlerOk_persistent (s : Loc) (γr : ReadNames) (F : List EntryModel → KVState)
    (h : Loc) : Persistent (dgHandlerOk (GF := GF) s γr F h) := by
  unfold dgHandlerOk; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `Get` of a key no pair of the list has (canonically) is `""`. -/
theorem hdrGet_absent (hs : List (GoString × GoString)) (k : GoString)
    (h : ∀ kv ∈ hs, kv.1 ≠ http.canonKey k) : http.hdrGet hs k = "" := by
  unfold http.hdrGet
  rw [List.find?_eq_none.2 (fun x hx => by simpa using h x hx)]
  rfl

/-- **The raft member's protocol admits the downgrade handler's answers**: at `dgPath` (neither
`/raft`, the snapshot path, nor under the stream prefix) every status but `403`, `410` is admitted,
and the handler's headers carry no `X-Server-Version` (`verHdrOk`). -/
theorem dgProtoOk_raft (Rh : RaftHttp GF) : dgProtoOk (raftProto Rh) := by
  refine ⟨fun R γk st w hp hst => ?_, fun R hs hp hk => ?_⟩
  · have h403 : st ≠ W64 403 := by
      intro h; subst h; simp at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp at hst
    refine raftProto_resp_intro' Rh R γk st w ?_
      (fun h => absurd (hp.symm.trans h.2) (by unfold leaseInternalPath dgPath; decide))
      (fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath dgPath; decide)) ?_
    · skip
      refine ⟨fun _ => h403, h410, fun hm => ?_, fun hm => ?_,
        fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath dgPath; decide),
        fun h => absurd (hp.symm.trans h.2) (by unfold raftVersionPath dgPath; decide)⟩
      · exfalso
        have h2 := hm.2
        rw [hp] at h2
        revert h2; unfold membersPath dgPath; decide
      · exfalso
        have h2 := hm.2.1
        rw [hp] at h2
        revert h2; unfold leaseInternalPath dgPath; decide
    · iintro %h
      exfalso
      have h2 := h.2
      rw [hp] at h2
      revert h2; unfold streamPfx dgPath; decide
  · show verHdrOk hs
    left
    apply hdrGet_absent
    intro kv hkv heq
    have h1 := hk kv hkv
    rw [heq] at h1
    revert h1; decide

/-- A fold keeping one of the elements it has seen (`route`'s): its result is the start's or one of
the list's. -/
theorem foldl_opt_mem {f : Option GoString → GoString → Option GoString}
    (hf : ∀ o p, f o p = some p ∨ ∃ b, o = some b ∧ f o p = some b) (P : GoString → Prop) :
    ∀ (L : List GoString) (init : Option GoString), (∀ b, init = some b → P b) →
      (∀ p ∈ L, P p) → ∀ pat, L.foldl f init = some pat → P pat
  | [], _, hi, _, pat, h => hi pat h
  | x :: xs, init, hi, hL, pat, h =>
    foldl_opt_mem hf P xs (f init x)
      (fun b hb => by
        rcases hf init x with h1 | ⟨b', hb', h2⟩
        · rw [h1] at hb; cases hb; exact hL x (by simp)
        · rw [h2] at hb; cases hb; exact hi _ hb')
      (fun p hp => hL p (by simp [hp])) pat h

/-- The pattern a path is routed to matches it. -/
theorem route_matches (pats : List GoString) (path pat : GoString)
    (h : http.route pats path = some pat) : http.patMatches pat path = true := by
  unfold http.route at h
  refine foldl_opt_mem ?_ (fun p => http.patMatches p path = true) _ none
    (fun b hb => by cases hb) (fun p hp => (List.mem_filter.1 hp).2) pat h
  intro o p
  cases o with
  | none => left; rfl
  | some b =>
    by_cases hlt : b.length < p.length
    · left; simp [hlt]
    · right; exact ⟨b, rfl, by simp [hlt]⟩

/-- **A request the mux routes to `dgPath` is to `dgPath`** (an exact pattern: no trailing `/`). -/
theorem dgPath_of_muxRoute (pats : List GoString) (R : http.HReq)
    (h : http.muxRoute pats R = some dgPath) : R.path = dgPath := by
  have hm := route_matches pats R.path dgPath (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  have hl : dgPath.getLast? ≠ some (W8 47) := by unfold dgPath; decide
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

/-- An `errors.New` error variable's value is `fmtErrorOk`. -/
theorem errVar_fmtErrorOk [_root_.Perennial.errors.Assumptions] (X msg : GoString) (e : GoInterface) :
    errorsNewVar (GF := GF) X msg -∗ globalAddr X ↦□ e -∗ fmtErrorOk e := by
  iintro #Hv #He
  iunfold errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, #HE⟩
  icombine He Hx gives %Heq
  subst Heq
  iapply errorString_fmtErrorOk x msg $$ HE

/-- **A read loop's error is one `fmt` formats by its `Error()`** (`readErrIs`): a context's error,
or one of the server's `errors.New` variables. -/
theorem readErrIs_fmtErrorOk [_root_.Perennial.context.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [_root_.Perennial.errors.Assumptions] (ii : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      readErrIs (GoInterface.ok ii) -∗ fmtErrorOk (GF := GF) (GoInterface.ok ii) := by
  iintro #Pe #Hr
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HNV, -⟩
  iunfold readErrIs at Hr
  icases Hr with (%Hn | #Hc | #Hs | #Hl | #Ht)
  · cases Hn
  · iapply go_etcd_io.etcd.cache.v3.isCtxErr_fmtErrorOk ii $$ Hc
  · ihave #Hv := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped)
      (m := go!"etcdserver: server stopped")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
    iapply errVar_fmtErrorOk $$ Hv Hs
  · ihave #Hv := errorsNewVars_mem
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged)
      (m := go!"etcdserver: leader changed")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
    iapply errVar_fmtErrorOk $$ Hv Hl
  · ihave #Hv := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout)
      (m := go!"etcdserver: request timed out")
      (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
    iapply errVar_fmtErrorOk $$ Hv Ht

/-- As an argument of a format's directive. -/
theorem readErrIs_isArg [_root_.Perennial.context.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [_root_.Perennial.errors.Assumptions] (ii : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      readErrIs (GoInterface.ok ii) -∗
      _root_.Perennial.fmt.isArg (GoInterface.ok ii) (.method fun _ => True) := by
  iintro #Pe #Hr
  ihave #Hf := readErrIs_fmtErrorOk ii $$ Pe Hr
  iunfold fmtErrorOk at Hf
  icases Hf with ⟨%h, #HE⟩
  iapply (fmt.isArg_error ii h.1 h.2)
  iexact HE

end lemmas

end EtcdGrove
end Perennial
