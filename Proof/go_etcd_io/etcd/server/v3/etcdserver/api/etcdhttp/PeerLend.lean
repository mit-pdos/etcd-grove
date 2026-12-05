/-
**The peer mux's per-request resource, lent to each route** (#85, h37, 2026-12-05;
`notes/newpeerhandler-assembly.md` §2, §5 item 4): `NewPeerHandler_dist`'s handler lends each request
`Rs_peer = peerReqRes γn τ ∗ threadTok` (`Serve`'s goroutine token, S1/S2); each route needs its own `X_r`
(`http.rsLends Rs_peer X_r`, then `http.handlerFor_lend`). No trusted text: definitions and proved lemmas.
Lean-first (no Rocq counterpart).

* raft (`srvServeRes γn τ`): the token framed (`etcdhttp.peerLend_raft`);
* lease (`levelTok 0`): the token's level 0 (`etcdhttp.peerLend_lease`);
* hashKV (`levelTok 0 ∗ mvccReaders E.γ 1`): level 0, and the store token of the gRPC run pool's item (level 3,
  `threadPool.borrowL`), the item's other two parts kept under the later the borrow gives
  (`etcdhttp.peerLend_hkv`; `mvccReaders` is timeless by mvcc's `persistent.law`);
* downgrade (`srvReadReader s γr`), version (`srvBemuReader s ∗ mvccReaders E.γ 1`): **only under a later**
  (`etcdhttp.peerLend_dgL`, `etcdhttp.peerLend_verL`, at `▷ X`). The run pool's item is not timeless (the two
  reader slots are `sync.ownRWMutex`, which holds the lock's invariant), `borrowL` gives `▷ R`, and nothing in a
  request's `handlerFor` contract (no later credit, unlike grpc's run contract, which has `£ 1`) strips it
  before the route's handler runs. So these two routes are lent at `▷ X`, and the assembly needs their route
  specs at the need `▷ X` (`EtcdServer.DowngradeEnabledHandler.specLater`, `etcdhttp.versionHandler.specRaftLater`
  below: the same triples at the need `▷ X`, true of Go since a handler takes a step, the call, before it reads
  `X`; not proved here).
* `EtcdServer.RaftHandler.specReg`: `RaftHandler.spec` with the handler one `Handle` accepts
  (`http.handlerRegOk`), which `newPeerHandler.spec` asks of its raft handler (`mux.Handle(RaftPrefix, h)`);
  true of Go (`Transport.Handler` returns the `*ServeMux` it built), not stated by `RaftHandler.spec` today.
* `etcdhttp.giveBackL_later`: `threadPool.giveBackL` for a copy under a later (the pool's invariant holds its
  copies under a later anyway). A fact of Perennial's `isThreadPoolL` (`notes/perennial-changes.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pool
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **Give a borrowed copy back from under a later** (`threadPool.giveBackL`, for `▷ R`: the pool's invariant
keeps its copies under the invariant's later). -/
theorem etcdhttp.giveBackL_later (N : Namespace) (l : Nat) (γ : GName) (R : IProp GF) (E : CoPset)
    (HN : ↑N ⊆ E) :
    threadPool.isThreadPoolL N l γ R ∗ threadPool.ownThreadLoan γ ∗ ▷ R ⊢ |={E}=> levelTok l := by
  iintro ⟨#Hinv, Hloan, HR⟩
  unfold threadPool.isThreadPoolL threadPool.ownThreadLoan
  iinv Hinv with Hi Hclose
  unfold threadPool.poolInvL
  icases Hi with ⟨%b, %m, >Hauth, >Htoks, HRs, >%Hle⟩
  icombine Hauth Hloan gives %Hb
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  imod ownTokAuth_delete_S γ b' $$ Hauth Hloan with Hauth
  icases (levelToks_add l b' 1).1 $$ Htoks with ⟨Htoks, Htok⟩
  imod Hclose $$ [Hauth Htoks HR HRs] with _
  · inext
    iexists b', m + 1
    simp only [List.replicate]
    iframe
    ipureintro; omega
  imodintro
  iexact Htok

end pool

section levels
variable {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]

/-- Levels 0 to 3 of a thread token, and the rest (`4 ≤ T`). -/
theorem etcdhttp.threadTok_levels0123 (HT : 4 ≤ hT.threadBound) :
    threadTok (GF := GF) ⊣⊢
      levelTok 0 ∗ levelTok 1 ∗ levelTok 2 ∗ levelTok 3 ∗ threadTokFrom 4 := by
  refine (threadTokFrom_succ 0 (by omega)).trans ?_
  refine sep_congr .rfl ((threadTokFrom_succ 1 (by omega)).trans ?_)
  refine sep_congr .rfl ((threadTokFrom_succ 2 (by omega)).trans ?_)
  exact sep_congr .rfl (threadTokFrom_succ 3 (by omega))

end levels

section lends
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The raft routes' need**: the transport's reader token, the goroutine's token framed. -/
theorem etcdhttp.peerLend_raft (γn : NetNames GF) (τ : SrvTr GF) :
    ⊢ http.rsLends iprop(peerReqRes γn τ ∗ threadTok) (srvServeRes γn τ) := by
  unfold peerReqRes
  exact http.rsLends_frame _ _

/-- **A route whose need is the peer's request view** (`peerReqRes γn τ`: the promote route's interim axiom). -/
theorem etcdhttp.peerLend_req (γn : NetNames GF) (τ : SrvTr GF) :
    ⊢ http.rsLends iprop(peerReqRes γn τ ∗ threadTok) (peerReqRes γn τ) :=
  http.rsLends_frame _ _

/-- **The lease routes' need**: level 0 of the goroutine's token. -/
theorem etcdhttp.peerLend_lease (Rs : IProp GF) :
    ⊢ http.rsLends iprop(Rs ∗ threadTok) (levelTok 0) := by
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Ht with ⟨H0, H1⟩
  imodintro
  iframe H0
  iintro H0
  imodintro
  iframe HR
  iapply (threadTok_level0 (GF := GF)).2
  iframe

/-- **The hashKV route's need**: level 0 of the goroutine's token, and the store token of the gRPC run pool's
item, borrowed with its level 3 (the item's two reader slots kept, under the borrow's later, until the give-back).
-/
theorem etcdhttp.peerLend_hkv (hMR : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n))
    (HT : 4 ≤ threadBound GF) (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvRunPool s E γr ⊢
      http.rsLends iprop(Rs ∗ threadTok) iprop(levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) := by
  have := hMR E.γ 1
  iintro #Hp
  iunfold srvRunPool at Hp
  icases Hp with ⟨%γ, #Hp⟩
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (etcdhttp.threadTok_levels0123 (GF := GF) HT).1 $$ Ht with ⟨H0, H1, H2, H3, H4⟩
  imod threadPool.borrowL srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp H3] with ⟨HI, Hl⟩
  · iframe; iframe #
  icases HI with ⟨>Hrd, Hrest⟩
  imodintro
  iframe H0 Hrd
  iintro ⟨H0, Hrd⟩
  ihave HI : iprop(▷ (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s)) $$ [Hrd Hrest]
  · inext; iframe
  imod etcdhttp.giveBackL_later srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp Hl HI] with H3
  · iframe; iframe #
  imodintro
  iframe HR
  iapply (etcdhttp.threadTok_levels0123 (GF := GF) HT).2
  iframe

/-- **The downgrade route's need, under a later**: the read loop's reader slot of the gRPC run pool's item,
borrowed with level 3 (the borrow gives it under a later; the item is not timeless). -/
theorem etcdhttp.peerLend_dgL (HT : 4 ≤ threadBound GF) (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) :
    srvRunPool s E γr ⊢ http.rsLends iprop(Rs ∗ threadTok) iprop(▷ srvReadReader s γr) := by
  iintro #Hp
  iunfold srvRunPool at Hp
  icases Hp with ⟨%γ, #Hp⟩
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (etcdhttp.threadTok_levels0123 (GF := GF) HT).1 $$ Ht with ⟨H0, H1, H2, H3, H4⟩
  imod threadPool.borrowL srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp H3] with ⟨HI, Hl⟩
  · iframe; iframe #
  icases HI with ⟨Hm, Hrd, Hbe⟩
  imodintro
  iframe Hrd
  iintro Hrd
  ihave HI : iprop(▷ (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s)) $$ [Hm Hrd Hbe]
  · inext; iframe
  imod etcdhttp.giveBackL_later srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp Hl HI] with H3
  · iframe; iframe #
  imodintro
  iframe HR
  iapply (etcdhttp.threadTok_levels0123 (GF := GF) HT).2
  iframe

/-- **The version route's need, under a later**: the `bemu` reader slot and the store token of the gRPC run
pool's item, borrowed with level 3. -/
theorem etcdhttp.peerLend_verL (HT : 4 ≤ threadBound GF) (Rs : IProp GF) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) :
    srvRunPool s E γr ⊢
      http.rsLends iprop(Rs ∗ threadTok) iprop(▷ (srvBemuReader s ∗ mvcc.api.mvccReaders E.γ 1)) := by
  iintro #Hp
  iunfold srvRunPool at Hp
  icases Hp with ⟨%γ, #Hp⟩
  unfold http.rsLends
  iintro !> ⟨HR, Ht⟩
  icases (etcdhttp.threadTok_levels0123 (GF := GF) HT).1 $$ Ht with ⟨H0, H1, H2, H3, H4⟩
  imod threadPool.borrowL srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp H3] with ⟨HI, Hl⟩
  · iframe; iframe #
  icases HI with ⟨Hm, Hrd, Hbe⟩
  ihave Hv : iprop(▷ (srvBemuReader s ∗ mvcc.api.mvccReaders E.γ 1)) $$ [Hm Hbe]
  · inext; iframe
  imodintro
  iframe Hv
  iintro Hv
  ihave HI : iprop(▷ (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s)) $$ [Hv Hrd]
  · inext; icases Hv with ⟨Hbe, Hm⟩; iframe
  imod etcdhttp.giveBackL_later srvRunN 3 γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp Hl HI] with H3
  · iframe; iframe #
  imodintro
  iframe HR
  iapply (etcdhttp.threadTok_levels0123 (GF := GF) HT).2
  iframe

end lends

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.RaftHandler()`, with the handler one `Handle` accepts** (`EtcdServer.RaftHandler.spec`'s triple, its
post adding `⌜http.handlerRegOk h⌝`): what `newPeerHandler.spec` asks of its raft handler. True of Go
(`s.r.transport.Handler()` returns the `*http.ServeMux` it built, a non-nil pointer), not yet stated by
`RaftHandler.spec`/`rafthttp.Transport.Handler.spec`. A hypothesis of `NewPeerHandler_dist.wp_proofG` until they
state it. -/
abbrev EtcdServer.RaftHandler.specReg : Prop :=
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (a : GoString),
  (netRh γn).owner a = id →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvNetMember γn s id τ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RaftHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      http.handlerOk (raftHttpNet (netRh γn)) a (srvServeRes γn τ) h }}

/-- **`s.DowngradeEnabledHandler()`, its route at the need `▷ srvReadReader s γr`**
(`EtcdServer.DowngradeEnabledHandler.spec`'s triple, the handler's per-request need under a later): what the
assembly can lend from the gRPC run pool (`etcdhttp.peerLend_dgL`). True of Go as the spec is: the handler's
`ServeHTTP` takes a step (its call) before it read-locks the read loop's lock. A hypothesis of
`NewPeerHandler_dist.wp_proofG` until the spec (and `downgradeEnabledHandler.ServeHTTP.spec`) is restated. -/
abbrev EtcdServer.DowngradeEnabledHandler.specLater : Prop :=
  ∀ (s lg : Loc) (γr : ReadNames) (F : List EntryModel → KVState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ dgSrvOk s γr F }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"DowngradeEnabledHandler"))
      (Val #()))
  {{ (h : GoInterface), RET #h; srvLgReader s ∗ ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (pats : List GoString), ⌜dgProtoOk (H.proto a)⌝ -∗
        http.handlerFor H a iprop(▷ srvReadReader s γr) pats dgPath h }}

/-- **The `/version` route axiom's triple at the need `▷ (srvBemuReader sp ∗ mvccReaders γ 1)`**
(`etcdhttp.versionHandler.specRaft`, the per-request need under a later): what the assembly can lend from the
gRPC run pool (`etcdhttp.peerLend_verL`). True of Go as the axiom is (the returned function's call is a step
before it reads either). A hypothesis of `NewPeerHandler_dist.wp_proofG`: the approved axiom is at the need
without the later, which the run pool cannot lend (a statement change for coordinator-E). -/
abbrev etcdhttp.versionHandler.specRaftLater : Prop :=
  ∀ (γn : NetNames GF) (pa : GoString) (sp lg : Loc) (γ : mvcc.api.MvccName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗ etcdhttp.verStoreOk sp γ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
        http.handlerFnFor (raftHttpNet (netRh γn)) pa
          iprop(▷ (srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1)) pats etcdhttp.verPath f }}

end specs

end EtcdGrove
end Perennial
