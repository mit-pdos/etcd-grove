/-
**The revocation's thread resources** (revoke-open, 2026-11-06; `notes/revoke-open-plan.md`, Scope
Q1–Q7 and "Draft pass 1", C.0; `notes/decisions.md`, "The revocation's thread levels"). Lean-first.

`revokeExpiredLeases` (`run`'s expiry arm) `GoAttach`es an *outer* goroutine (`Logger()`,
`ensureLeadership()`, then a `GoAttach` per lease) whose *inner* goroutines `WithRoot` and
`LeaseRevoke`. Rounds overlap without bound, so the reader slots these goroutines hold come from
pools backed by thread tokens (`threadPool.isThreadPoolL`), borrowed with one level of a token each:

| level | what |
|---|---|
| 0 | a started goroutine's slot in `s.wg` (`goAttachInv`) |
| 1 | `wg.Add`'s pending token; `raftPool` (`lgMu`) |
| 2 | the outer pool `B` (`wgMu` ∗ `read.mux`); the inner pool `I` (`leadTimeMu` ∗ `E.RD`; per-type stage B: moved from 1, so that a gRPC run holds `raftPool` and `I` at once) |
| 3 | `ensureLeadership`'s token (`tickMu`'s pool at level 3, `rnTickPool`; srvloops2); (per-type stage B) the gRPC run pool |

Levels 0–1 exist at every thread bound; levels 2–3 need `srvRevokeLevels` (`srvRevokeK` levels,
`RevokeLevels.lean`), which only the revocable run configuration carries (`lease.runCfg`,
`LeaseRun.lean`). Below `revokeExpiredLeases`'s spec, which names `srvRevokesLeases`,
`srvRevokeLevels` and `srvRevokeCtx` (`LeaseRun.lean` imports that spec, so they cannot live there).

(Review round 1, S1, 2026-11-06) The bundles and the pools are sealed, and the revocation's proof
takes from them only through narrow laws, one per use: the pools' borrows and give-backs
(`srvRevokeCtx_outerBorrow`/`srvRevokeOuterLoan_giveBack`, `srvRevokeCtx_innerBorrow`/
`srvRevokeInnerLoan_giveBack`), `raftPool` (`srvRevokeCtx_raftPool`), the bound `ensureLeadership`
takes (`srvRevokeCtx_bound`), the views (`srvRevokeCtx_views`), `WithRoot`'s premise
(`srvRevokeCtx_withRoot`), the credential (`srvRevokeCtx_cred`) and the context
(`srvRevokeCtx_ctx`). (Per-type stage B2) A gRPC run borrows `I` from the built part a member
holds (`srvRevokeBuilt_innerBorrow`, in `srvServeStock`), and the run pool's `initL` takes the bound
from it (`srvRevokeBuilt_bound`).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRunRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthGuard
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeLevels
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthDerive
public import Proof.context.ReqKeys
public import Perennial.Proof.context.ValueCtxContext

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
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The cluster revokes leases** (moved from `LeaseRevoke.lean`, 2026-11-06, revoke-open: the
revocation's spec names it; see that file's header): the KV names' lease mode `revocable` (the
cluster's requests may revoke leases, `revokePropOk`). (Auth-lease S3b, 2026-11-15: until then also
auth off; the auth-on apply thread admits revocations since S3a, and `LeaseRevoke.spec` is at
`isServerReqM E.authOn`.) -/
def srvRevokesLeases (E : apply.AEnv GF) (ρ : ReqNames) : Prop :=
  ρ.rd.kv.lm = .revocable

/-- **The level bound the revocation's goroutines need** (revoke-open Q1 (a2), Q2 (ii)): levels
`0 … srvRevokeK - 1` of a thread token exist (see the file header). Only the revocable run
configuration carries it (`lease.runCfg`), so no other spec names the bound. -/
def srvRevokeLevels : Prop := srvRevokeK ≤ threadBound GF

/-- **The level bound a serving member needs** (per-type stage B, r5 §3.3): levels
`0 … srvLevelK - 1` of a thread token exist. Taken only where a gRPC run's adapter borrows level 3
(the served theorems, the serving Main/Start specs) and a stream run lends level 4 (k8s 7f-4); one
more than `srvRevokeLevels` (`srvRevokeLevels_of_srvLevels`). -/
def srvLevels : Prop := srvLevelK ≤ threadBound GF

theorem srvRevokeLevels_of_srvLevels (h : srvLevels (GF := GF)) : srvRevokeLevels (GF := GF) := by
  unfold srvLevels srvLevelK at h; unfold srvRevokeLevels; omega

/-- `srvLevels` at a thread bound `max m srvLevelK`. -/
theorem srvLevels_of_max {m : Nat} (h : threadBound GF = max m srvLevelK) :
    srvLevels (GF := GF) := by
  unfold srvLevels; rw [h]; exact Nat.le_max_right _ _

/-- `srvRevokeLevels` at a thread bound `max m srvLevelK` (the etcd examples' adequacy lemmas'). -/
theorem srvRevokeLevels_of_max {m : Nat} (h : threadBound GF = max m srvLevelK) :
    srvRevokeLevels (GF := GF) :=
  srvRevokeLevels_of_srvLevels (srvLevels_of_max h)

/-- The copies in each of the revocation's pools: one fewer than the server's thread bound's limit
(`threadBound GF ≤ backend.rdPoolN`, `isServerBuilt`'s `%Hbound`), what `threadPool.initL` needs. -/
@[word_unfold] def srvRevokePoolN : Nat := backend.rdPoolN - 1

/-- The outer pool's namespace. -/
def srvRevokeOuterN : Namespace := nroot .@ "srvRevokeOuter"
/-- The inner pool's namespace. -/
def srvRevokeInnerN : Namespace := nroot .@ "srvRevokeInner"

/-- **The outer pool `B`** (revoke-open Q7; level 2; sealed): what the outer goroutine holds for
its loop, a reader slot of `wgMu` at `GoAttach`'s names `γg` (its `GoAttach`es) and one of the read
loop's lock (`ensureLeadership`'s `LinearizableReadNotify`). Carved by `start` from `srvStarted`'s
stocks (`srvRevokeOuterPool_intro`). -/
@[no_expose] def srvRevokeOuterPool (s : Loc) (γr : ReadNames) (γg : GoNames) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvRevokeOuterN 2 γ
    iprop(srvWgReaderAt s γg ∗ srvReadReader s γr))

instance srvRevokeOuterPool_persistent (s : Loc) (γr : ReadNames) (γg : GoNames) :
    Persistent (srvRevokeOuterPool (GF := GF) s γr γg) := by
  unfold srvRevokeOuterPool; infer_instance

/-- **A loan of the outer pool** (sealed; exclusive): what the borrower gives back with the slots
(`srvRevokeOuterLoan_giveBack`). -/
@[no_expose] def srvRevokeOuterLoan (s : Loc) (γr : ReadNames) (γg : GoNames) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvRevokeOuterN 2 γ
    iprop(srvWgReaderAt s γg ∗ srvReadReader s γr) ∗ threadPool.ownThreadLoan γ)

/-- The namespace of the inner pool's copy at level 1. -/
def srvRevokeInnerN1 : Namespace := nroot .@ "srvRevokeInner1"

/-- **The inner pool's slots** `srvLeadTimeReader s ∗ RD`, as `NewServer` pools them before its environment is built
(sealed; persistent): a level-2 pool, and (#102 item 11, 2026-12-22), where threads have no level 2 (`threadBound ≤ 2`), a
level-1 pool too, for a goroutine which has only a level of its own and does not know the thread bound (`GoAttach`'s
`updateClusterVersionV3`, `srvRevokeBuilt_tokBorrow`). -/
@[no_expose] def srvRevokeInnerPools (s : Loc) (RD : IProp GF) : IProp GF :=
  iprop((∃ γ : GName, threadPool.isThreadPoolL srvRevokeInnerN 2 γ iprop(srvLeadTimeReader s ∗ RD)) ∗
    (⌜2 < threadBound GF⌝ ∨
      ∃ γ : GName, threadPool.isThreadPoolL srvRevokeInnerN1 1 γ iprop(srvLeadTimeReader s ∗ RD)))

instance srvRevokeInnerPools_persistent (s : Loc) (RD : IProp GF) :
    Persistent (srvRevokeInnerPools (GF := GF) s RD) := by
  unfold srvRevokeInnerPools; infer_instance

/-- **The inner pool `I`** (revoke-open Q7; level 2, per-type stage B: until then 1; sealed): what an inner goroutine holds for its
`WithRoot` and `LeaseRevoke`, a reader slot of `leadTimeMu` and the auth store's reader resource.
Built by `NewServer` from `leadTimeMu`'s rest and `E.RD`'s supply (Q6; `srvRevokeInnerPools_alloc`). -/
@[no_expose] def srvRevokeInnerPool (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  srvRevokeInnerPools s E.RD

instance srvRevokeInnerPool_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvRevokeInnerPool (GF := GF) s E) := by
  unfold srvRevokeInnerPool; infer_instance

/-- **A loan of the inner pool** (sealed; exclusive). -/
@[no_expose] def srvRevokeInnerLoan (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvRevokeInnerN 2 γ
    iprop(srvLeadTimeReader s ∗ E.RD) ∗ threadPool.ownThreadLoan γ)

/-- **The outer pool, from a level-2 thread pool of its slots** (`start`). -/
theorem srvRevokeOuterPool_intro (s : Loc) (γr : ReadNames) (γg : GoNames) (γ : GName) :
    threadPool.isThreadPoolL srvRevokeOuterN 2 γ
        iprop(srvWgReaderAt (GF := GF) s γg ∗ srvReadReader s γr) ⊢
      srvRevokeOuterPool s γr γg := by
  unfold srvRevokeOuterPool
  iintro #H
  iexists γ
  iexact H

/-- **The inner pool's slots, pooled** (`NewServer`, which pairs the slots in their own form: `srvLeadTimeReader`
unfolded; rdslot, 2026-11-22: each with a reader slot of the transport, `srvTrReader`). (Moved from `NewServer.lean`,
review round 1.) -/
theorem srvRevokeInnerPools_alloc (s : Loc) (RD : IProp GF) (Em : CoPset)
    (h : threadBound GF ≤ srvRevokePoolN + 1) :
    ([∗list] _x ∈ List.replicate srvRevokePoolN (),
        iprop((sync.ownRWMutex (srvLeadTimeMuAddr s) (leadTimeP s) ∗ srvTrReader s) ∗ RD)) ⊢
      |={Em}=> srvRevokeInnerPools s RD := by
  have hN : srvRevokePoolN = 1 + (srvRevokePoolN - 1) := by unfold srvRevokePoolN backend.rdPoolN; omega
  have hN2 : 1 ≤ srvRevokePoolN - 1 := by unfold srvRevokePoolN backend.rdPoolN; omega
  by_cases hT : 2 < threadBound GF
  · iintro HL
    imod threadPool.initL srvRevokeInnerN 2 _ Em srvRevokePoolN h $$ HL with ⟨%γ, #HI⟩
    imodintro
    unfold srvRevokeInnerPools srvLeadTimeReader
    isplitl
    · iexists γ; iexact HI
    ileft; ipureintro; exact hT
  · generalize hk : srvRevokePoolN - 1 = k at hN hN2
    rw [hN, ← List.replicate_append_replicate]
    iintro HL
    ihave ⟨HL1, HL⟩ := (BigSepL.bigSepL_append).1 $$ HL
    imod threadPool.initL srvRevokeInnerN1 1 _ Em 1 (by omega) $$ HL1 with ⟨%γ1, #HI1⟩
    imod threadPool.initL srvRevokeInnerN 2 _ Em k (by omega) $$ HL with ⟨%γ, #HI⟩
    imodintro
    unfold srvRevokeInnerPools srvLeadTimeReader
    isplitl
    · iexists γ; iexact HI
    iright; iexists γ1; iexact HI1

/-- **The inner pool, from its pooled slots** (`NewServer`). -/
theorem srvRevokeInnerPool_intro (s : Loc) (E : apply.AEnv GF) :
    srvRevokeInnerPools (GF := GF) s E.RD ⊢ srvRevokeInnerPool s E := by
  unfold srvRevokeInnerPool; exact .rfl

/-- **What `NewServer` builds for the revocation** (sealed; persistent): the inner pool, the
transport's pool of `lgMu` readers (`raftPool`, leveled at 1, Q3), the auth store's concrete
pointer (`WithRoot`'s receiver) and (revoke-open pass 2, 2026-11-06) the server's thread bound
within the backend's pool of readers (`NewServer`'s premise: what `ensureLeadership`'s bound
`threadBound GF ≤ 2 ^ 30 - 1` comes from in the revocation's outer goroutine). -/
@[no_expose] def srvRevokeBuilt (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvRevokeInnerPool s E ∗ raftPool (srvLgReader s) ∗
    (∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl) ∗ ⌜threadBound GF ≤ backend.rdPoolN⌝)

instance srvRevokeBuilt_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvRevokeBuilt (GF := GF) s E) := by
  unfold srvRevokeBuilt; infer_instance

/-- The transport's pool of `lgMu` readers, out of the revocation's built part (`start`'s
`GoAttach` protocol, `srvGoAttachOk`). -/
theorem srvRevokeBuilt_raftPool (s : Loc) (E : apply.AEnv GF) :
    srvRevokeBuilt (GF := GF) s E ⊢ raftPool (srvLgReader s) := by
  iintro #H
  iunfold srvRevokeBuilt at H
  icases H with ⟨-, #Hp, -, -⟩
  iexact Hp

/-- **The revocation's built part, from its pieces** (`NewServer`). -/
theorem srvRevokeBuilt_intro (s : Loc) (E : apply.AEnv GF) (stl : Loc) :
    srvRevokeInnerPool (GF := GF) s E ∗ raftPool (srvLgReader s) ∗
      srvAuthStoreAddr s ↦□ auth.authIface stl ∗ ⌜threadBound GF ≤ backend.rdPoolN⌝ ⊢
    srvRevokeBuilt s E := by
  iintro ⟨#HI, #Hp, #Ha, %Hb⟩
  iunfold srvRevokeBuilt
  iframe HI Hp
  isplitl
  · iexists stl; iexact Ha
  ipureintro; exact Hb

/-- The revocation worker gets the request and read views at the deployment's
auth setting. It also keeps the server context's parent chain for attaching
a root token as incoming metadata. Startup constructs these together with
the worker pool, the auth store's mode and the request id credential. -/
@[no_expose] def srvRevokeCtx (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) : IProp GF :=
  iprop(srvRevokeBuilt s E ∗ srvRevokeOuterPool s γr γg ∗
    ((isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr) ∗
      ⌜∃ γa : auth.AuthNames, E.authMode = .on γa⌝) ∗
    □ (|==> idCred ρ.ids 1) ∗
    (∃ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      srvCtxAddr s ↦□ GoInterface.ok ctx ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
        trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
        _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ∗
        _root_.Perennial.context.innerCancelCtx ctx cd))

instance srvRevokeCtx_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) : Persistent (srvRevokeCtx (GF := GF) s E ρ γr γg) := by
  unfold srvRevokeCtx; infer_instance

/-- **The revocation's bundle, from its pieces** (`start`). -/
theorem srvRevokeCtx_intro (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeBuilt (GF := GF) s E ∗ srvRevokeOuterPool s γr γg ∗
      ((isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr) ∗
        ⌜∃ γa : auth.AuthNames, E.authMode = .on γa⌝) ∗
      □ (|==> idCred ρ.ids 1) ∗
      (∃ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
        srvCtxAddr s ↦□ GoInterface.ok ctx ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
        trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
        _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ∗
        _root_.Perennial.context.innerCancelCtx ctx cd) ⊢
    srvRevokeCtx s E ρ γr γg := by
  unfold srvRevokeCtx; exact .rfl

/-- **Borrow the outer pool's slots** with level 2 of a thread token (and a later credit): the
outer goroutine's for its loop, and its caller's for the round's `GoAttach`. -/
theorem srvRevokeCtx_outerBorrow (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) (Em : CoPset) (HN : ↑srvRevokeOuterN ⊆ Em) :
    £ 1 ∗ srvRevokeCtx (GF := GF) s E ρ γr γg ∗ levelTok 2 ⊢
      |={Em}=> (srvWgReaderAt s γg ∗ srvReadReader s γr) ∗ srvRevokeOuterLoan s γr γg := by
  iintro ⟨Hlc, #H, H2⟩
  iunfold srvRevokeCtx at H
  icases H with ⟨-, #HB, -, -, -⟩
  iunfold srvRevokeOuterPool at HB
  icases HB with ⟨%γ, #HB⟩
  imod threadPool.borrowL_lc srvRevokeOuterN 2 γ
      iprop(srvWgReaderAt s γg ∗ srvReadReader s γr) Em HN $$ [Hlc HB H2] with ⟨HR, Hl⟩
  · iframe Hlc H2; iexact HB
  imodintro
  iframe HR
  iunfold srvRevokeOuterLoan
  iexists γ
  iframe Hl
  iexact HB

/-- **Give the outer pool's slots back**, for level 2 of the token. -/
theorem srvRevokeOuterLoan_giveBack (s : Loc) (γr : ReadNames) (γg : GoNames) (Em : CoPset)
    (HN : ↑srvRevokeOuterN ⊆ Em) :
    srvRevokeOuterLoan (GF := GF) s γr γg ∗ srvWgReaderAt s γg ∗ srvReadReader s γr ⊢
      |={Em}=> levelTok 2 := by
  iintro ⟨Hl, Hwr, Hrd⟩
  iunfold srvRevokeOuterLoan at Hl
  icases Hl with ⟨%γ, #HB, Hl⟩
  iapply threadPool.giveBackL srvRevokeOuterN 2 γ
    iprop(srvWgReaderAt s γg ∗ srvReadReader s γr) Em HN
  iframe Hl Hwr Hrd
  iexact HB

/-- **Borrow the inner pool's slots** with level 2 of a thread token (and a later credit): an inner
goroutine's, for `WithRoot` and `LeaseRevoke`. -/
theorem srvRevokeCtx_innerBorrow (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) (Em : CoPset) (HN : ↑srvRevokeInnerN ⊆ Em) :
    £ 1 ∗ srvRevokeCtx (GF := GF) s E ρ γr γg ∗ levelTok 2 ⊢
      |={Em}=> (srvLeadTimeReader s ∗ E.RD) ∗ srvRevokeInnerLoan s E := by
  iintro ⟨Hlc, #H, H1⟩
  iunfold srvRevokeCtx at H
  icases H with ⟨#Hb, -, -, -, -⟩
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨#HI, -, -, -⟩
  iunfold srvRevokeInnerPool at HI
  iunfold srvRevokeInnerPools at HI
  icases HI with ⟨⟨%γ, #HI⟩, -⟩
  imod threadPool.borrowL_lc srvRevokeInnerN 2 γ iprop(srvLeadTimeReader s ∗ E.RD) Em HN
    $$ [Hlc HI H1] with ⟨HR, Hl⟩
  · iframe Hlc H1; iexact HI
  imodintro
  iframe HR
  iunfold srvRevokeInnerLoan
  iexists γ
  iframe Hl
  iexact HI

/-- **Give the inner pool's slots back**, for level 2 of the token. -/
theorem srvRevokeInnerLoan_giveBack (s : Loc) (E : apply.AEnv GF) (Em : CoPset)
    (HN : ↑srvRevokeInnerN ⊆ Em) :
    srvRevokeInnerLoan (GF := GF) s E ∗ srvLeadTimeReader s ∗ E.RD ⊢ |={Em}=> levelTok 2 := by
  iintro ⟨Hl, Hlt, HRD⟩
  iunfold srvRevokeInnerLoan at Hl
  icases Hl with ⟨%γ, #HI, Hl⟩
  iapply threadPool.giveBackL srvRevokeInnerN 2 γ iprop(srvLeadTimeReader s ∗ E.RD) Em HN
  iframe Hl Hlt HRD
  iexact HI

/-- **Borrow the inner pool's slots from the built part** (per-type stage B2, r5 §3.3): a gRPC run's
level-2 loan, from what a member `NewServer` built holds (`srvServeStock`'s `srvRevokeBuilt`), with
level 2 of a thread token and a later credit; given back with `srvRevokeInnerLoan_giveBack`. -/
theorem srvRevokeBuilt_innerBorrow (s : Loc) (E : apply.AEnv GF) (Em : CoPset)
    (HN : ↑srvRevokeInnerN ⊆ Em) :
    £ 1 ∗ srvRevokeBuilt (GF := GF) s E ∗ levelTok 2 ⊢
      |={Em}=> (srvLeadTimeReader s ∗ E.RD) ∗ srvRevokeInnerLoan s E := by
  iintro ⟨Hlc, #Hb, H2⟩
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨#HI, -, -, -⟩
  iunfold srvRevokeInnerPool at HI
  iunfold srvRevokeInnerPools at HI
  icases HI with ⟨⟨%γ, #HI⟩, -⟩
  imod threadPool.borrowL_lc srvRevokeInnerN 2 γ iprop(srvLeadTimeReader s ∗ E.RD) Em HN
    $$ [Hlc HI H2] with ⟨HR, Hl⟩
  · iframe Hlc H2; iexact HI
  imodintro
  iframe HR
  iunfold srvRevokeInnerLoan
  iexists γ
  iframe Hl
  iexact HI

/-- **A loan of the inner pool to a goroutine's levels** (sealed; exclusive; `srvRevokeBuilt_tokBorrow`): at level 2, the
other levels kept, or, where threads have none, at level 1. -/
@[no_expose] def srvRevokeTokLoan (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop((⌜2 < threadBound GF⌝ ∗ levelTok 1 ∗ threadTokFrom 3 ∗ srvRevokeInnerLoan s E) ∨
    (⌜1 < threadBound GF⌝ ∗ threadTokFrom 2 ∗ ∃ γ : GName,
      threadPool.isThreadPoolL srvRevokeInnerN1 1 γ iprop(srvLeadTimeReader s ∗ E.RD) ∗ threadPool.ownThreadLoan γ))

/-- **Borrow the inner pool's slots with a goroutine's levels from 1** (#102 item 11, 2026-12-22), whatever the thread
bound above 1: what `GoAttach` gives the goroutine it runs. -/
theorem srvRevokeBuilt_tokBorrow (s : Loc) (E : apply.AEnv GF) (h1 : 1 < threadBound GF) :
    £ 1 ∗ srvRevokeBuilt (GF := GF) s E ∗ threadTokFrom 1 ⊢
      |={⊤}=> (srvLeadTimeReader s ∗ E.RD) ∗ srvRevokeTokLoan s E := by
  iintro ⟨Hlc, #Hb, HT⟩
  by_cases h2 : 2 < threadBound GF
  · ihave ⟨H1, HT⟩ := (threadTokFrom_succ 1 h1).1 $$ HT
    ihave ⟨H2, HT⟩ := (threadTokFrom_succ 2 h2).1 $$ HT
    imod srvRevokeBuilt_innerBorrow s E ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc H2] with ⟨HR, Hl⟩
    · iframe Hlc H2; iexact Hb
    imodintro
    iframe HR
    iunfold srvRevokeTokLoan
    ileft
    iframe H1 HT Hl
    ipureintro; exact h2
  · iunfold srvRevokeBuilt at Hb
    icases Hb with ⟨#HI, -, -, -⟩
    iunfold srvRevokeInnerPool at HI
    iunfold srvRevokeInnerPools at HI
    icases HI with ⟨-, (%h | ⟨%γ, #HI⟩)⟩
    · exact absurd h h2
    ihave ⟨H1, HT⟩ := (threadTokFrom_succ 1 h1).1 $$ HT
    imod threadPool.borrowL_lc srvRevokeInnerN1 1 γ iprop(srvLeadTimeReader s ∗ E.RD) ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hlc H1] with ⟨HR, Hl⟩
    · iframe Hlc H1; iexact HI
    imodintro
    iframe HR
    iunfold srvRevokeTokLoan
    iright
    isplitr
    · ipureintro; exact h1
    iframe HT
    iexists γ
    iframe Hl
    iexact HI

/-- **Give the slots back**, for the goroutine's levels. -/
theorem srvRevokeTokLoan_giveBack (s : Loc) (E : apply.AEnv GF) :
    srvRevokeTokLoan (GF := GF) s E ∗ srvLeadTimeReader s ∗ E.RD ⊢ |={⊤}=> threadTokFrom 1 := by
  iintro ⟨Hl, Hlt, HRD⟩
  iunfold srvRevokeTokLoan at Hl
  icases Hl with (⟨%h2, H1, HT, Hl⟩ | ⟨%h1, HT, ⟨%γ, #HI, Hl⟩⟩)
  · imod srvRevokeInnerLoan_giveBack s E ⊤ (fun _ _ => CoPset.mem_full) $$ [Hl Hlt HRD] with H2
    · iframe
    imodintro
    iapply (threadTokFrom_succ 1 (by omega)).2
    iframe H1
    iapply (threadTokFrom_succ 2 h2).2
    iframe
  · imod threadPool.giveBackL srvRevokeInnerN1 1 γ iprop(srvLeadTimeReader s ∗ E.RD) ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hl Hlt HRD] with H1
    · iframe Hl Hlt HRD; iexact HI
    imodintro
    iapply (threadTokFrom_succ 1 h1).2
    iframe

/-- **The two pools a gRPC run borrows from the built part** (per-type stage B3, r5 §3.4): `raftPool`'s
`lgMu` readers at level 1 and the inner pool `I` (`leadTimeMu` ∗ `E.RD`) at level 2, as the
adapters (`grpcRunOkMd_of_pools`) take them. -/
theorem srvRevokeBuilt_runPools (s : Loc) (E : apply.AEnv GF) :
    srvRevokeBuilt (GF := GF) s E ⊢ ∃ γ₁ γ₂ : GName,
      threadPool.isThreadPoolL raftPoolN 1 γ₁ (srvLgReader s) ∗
      threadPool.isThreadPoolL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) := by
  iintro #Hb
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨#HI, #Hp, -, -⟩
  iunfold srvRevokeInnerPool at HI
  iunfold srvRevokeInnerPools at HI
  icases HI with ⟨⟨%γ₂, #HI⟩, -⟩
  iunfold raftPool at Hp
  icases Hp with ⟨%γ₁, #Hp⟩
  iexists γ₁, γ₂
  iframe #

/-- The server's thread bound within the backend's pool of readers, out of the revocation's built
part (`NewServer`'s premise; per-type stage B2: what the gRPC run pool's `threadPool.initL` needs,
`srvRunPool_init`). -/
theorem srvRevokeBuilt_bound (s : Loc) (E : apply.AEnv GF) :
    srvRevokeBuilt (GF := GF) s E ⊢ ⌜threadBound GF ≤ backend.rdPoolN⌝ := by
  iintro #Hb
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨-, -, -, %Hbnd⟩
  ipureintro
  exact Hbnd

/-- The transport's pool of `lgMu` readers (the outer goroutine's `Logger()`). -/
theorem srvRevokeCtx_raftPool (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ raftPool (srvLgReader s) := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨#Hb, -, -, -, -⟩
  iapply srvRevokeBuilt_raftPool $$ Hb

/-- The thread bound within Go's limit of an `RWMutex`'s readers (`ensureLeadership`'s premise). -/
theorem srvRevokeCtx_bound (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨#Hb, -, -, -, -⟩
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨-, -, -, %Hbnd⟩
  ipureintro
  word

/-- **Along a log with no `AuthEnable`, every state the auth history records is disabled**
(`admStatesR`'s fold, from a disabled state; `kvRaftOfOn_disabled` one entry at a time). -/
theorem admStatesR_disabled (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (acc : OnState × List auth.AuthState),
      acc.1.1.enabled = false → (∀ x ∈ acc.2, x.enabled = false) → noAuthEnable c₀ A →
      ∀ x ∈ (A.foldl (admStep c₀ ch) acc).2, x.enabled = false
  | [], _, _, h2, _ => h2
  | m :: A, acc, h1, h2, hA => by
    rw [List.foldl_cons]
    have hm : (kvEntryOn c₀ ch acc.1 m).1.enabled = false :=
      (kvRaftOfOn_disabled c₀ ch acc.1 [m] h1
        (noAuthEnable_sub c₀ (fun m' hm' => by
          rw [List.mem_singleton] at hm'; subst hm'; exact List.mem_cons_self) hA)).1
    refine admStatesR_disabled c₀ ch A (admStep c₀ ch acc m) hm ?_
      (noAuthEnable_sub c₀ (fun m' hm' => List.mem_cons_of_mem _ hm') hA)
    intro x hx
    unfold admStep at hx
    split at hx
    · rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · exact hm
    · exact h2 x hx

/-- **With no `AuthEnable` committed, the auth history along the log is disabled.** -/
theorem admStates_disabled (γk : KVNames) (L : List EntryModel) (h : noAuthEnable γk.c0 L) :
    ∀ x ∈ admStates γk L, x.enabled = false := by
  unfold admStates admStatesR
  refine admStatesR_disabled γk.c0 γk.ch0 L _ srvAuthSt0_enabled ?_ h
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact srvAuthSt0_enabled

/-- `auth.authStateAt_capped`, without the auth package's assumptions (which that file's section
includes in every theorem, unused). -/
theorem authStateAt_capped' (st : Loc) (R : IProp GF) (γa : auth.AuthNames) (i : Nat)
    (s : auth.AuthState) (E : CoPset) (hE : ↑(nroot.@"authRev") ⊆ E) :
    auth.authInv (GF := GF) st R (.on γa) ∗ auth.authStateAt γa i s ={E}=∗
      ∃ C, auth.capLb γa C ∗ ⌜C[i]? = some s⌝ := by
  iintro ⟨#Hinv, #Hs⟩
  iunfold auth.authInv at Hinv
  icases Hinv with ⟨-, #Hrev, -⟩
  iinv Hrev with Hi Hclose
  iunfold auth.revInv at Hi
  icases Hi with ⟨%r, >Hr, Hv, >Hc, Hf⟩
  iunfold auth.revCur at Hc
  icases Hc with ⟨%stc, Hc, %Hrc, %hh, Hq, #Hcl⟩
  ihave %Hlk := auth.authHistRev_lookup γa hh i s $$ Hq Hs
  imod Hclose $$ [Hr Hv Hc Hq Hf] with -
  · inext; iunfold auth.revInv; iexists r; iframe Hr Hv Hf
    iunfold auth.revCur; iexists stc; iframe Hc; isplitr
    · ipureintro; exact Hrc
    · iexists hh; iframe Hq Hcl
  imodintro
  iexists hh; iframe Hcl; ipureintro; exact Hlk

/-- **At the deployment's auth setting `false`, every state the auth store records is disabled**
(no-mode N3 m5a, 2026-12-06; `authStateAt_setup`'s path): the state is below the cap
(`auth.authStateAt_capped`), which the tie keeps at the history of a committed log (`authHistTie`),
a prefix of the KV invariant's log, along which no `AuthEnable` has committed (`kvInv`'s
`γk.au = false → noAuthEnable`), so the history is disabled (`admStates_disabled`). -/
theorem authStateAt_disabled (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames) (i : Nat)
    (st : auth.AuthState) (hγa : E.authMode = .on γa) (hau : γr.kv.au = false) :
    srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗ authHistTie E γr ∗ auth.authStateAt γa i st
      ={⊤}=∗ ⌜st.enabled = false⌝ := by
  have hT : ∀ (N : Namespace), (↑N : CoPset) ⊆ ⊤ := fun _ _ _ => CoPset.mem_full
  unfold authHistTie
  rw [hγa]
  iintro ⟨#Hrl, #Hkv, ⟨⟨%stl, %R, #Hinv⟩, #Htinv⟩, #Hs⟩
  imod authStateAt_capped' stl R γa i st ⊤ (hT _) $$ [Hinv Hs] with ⟨%C, #HC, %hC⟩
  · isplitl []
    · iexact Hinv
    · iexact Hs
  iinv Htinv with Hi Hclose
  icases Hi with ⟨%A₀, >#HA₀, >Hcap⟩
  ihave %p1 := auth.capAuth_lb_prefix γa _ C $$ [$Hcap $HC]
  imod Hclose $$ [Hcap] with -
  · inext; iexists A₀; iframe HA₀; iexact Hcap
  imod srvReqLogLb_of_rlogLb γr.raft ⊤ (hT _) A₀ $$ Hrl HA₀ with ⟨%L₀, #HL₀, %heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hki, -⟩
  have HkvM := kvMainN_sub_of (hT kvN)
  iinv Hki with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  ihave ⟨HL, %Hp⟩ := srvReqLogLb_prefix γr.raft L L₀ $$ [HL HL₀]
  · iframe HL HL₀
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  obtain ⟨-, -, -, hc, -, -, -, -, -, hnae⟩ := Hok
  have he : admStates γr.kv A₀ = admStates γr.kv L₀ := admStates_eqv γr.raft γr.kv A₀ L₀ heqv hc
  have hall : ∀ x ∈ auth.bootState :: admStates γr.kv A₀, x.enabled = false := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · rw [he] at hx
      exact admStates_disabled γr.kv L₀
        (noAuthEnable_sub _ (fun m hm => Hp.subset hm) (noAuthEnable_of_noAdminAbove _ _ (hnae hau))) x hx
  obtain ⟨t, ht⟩ := p1
  exact hall st (by rw [← ht]; exact List.mem_append_left _ (List.mem_of_getElem? hC))

/-- Startup already has both views. Keep them at the actual deployment mode. -/
theorem srvRevokeCtx_viewsM (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨-, -, ⟨#Hv, -⟩, -, -⟩
  iexact Hv

theorem srvRevokeCtx_views (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) (h : ρ.kv.au = false) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ isServerReqM false s E ρ ∗ isServerReadM false s E γr := by
  rw [← h]
  exact srvRevokeCtx_viewsM s E ρ γr γg

/-- The server's auth store runs in the mode `on` (every built server's, `start`'s premise). -/
theorem srvRevokeCtx_authOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ ⌜∃ γa : auth.AuthNames, E.authMode = .on γa⌝ := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨-, -, ⟨-, %h⟩, -, -⟩
  ipureintro; exact h

/-- **`WithRoot`'s premise** (review round 1, S3, 2026-11-06): at the deployment's auth setting
`false`, the auth store's pointer and its `IsAuthEnabled` contract with the verdict of the mode
`off`, at `E.RD` (the store's contract, `srvAuthAt`, at the pointer `NewServer` recorded). (No-mode
N3 m5a, 2026-12-06: until then with auth off, the verdict the store's contract gave at `.off`; now the
store runs at `.on γa` and its verdict, a recorded state's flag, is `false` because no `AuthEnable`
has committed: `authStateAt_disabled`.) -/
theorem srvRevokeCtx_withRoot (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) (h : ρ.kv.au = false) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        □ ({{ E.RD }} (App (Val (stl @!! go.GoType.PointerType
            go_etcd_io.etcd.server.v3.auth.authStore.ty @!! go!"IsAuthEnabled")) (Val #()))
          {{ (b : Bool), RET #b; E.RD ∗ auth.enabledVerdict .off b }}) := by
  iintro #H
  ihave ⟨#Hq, #Hr⟩ := srvRevokeCtx_views s E ρ γr γg h $$ H
  ihave %hon := srvRevokeCtx_authOn s E ρ γr γg $$ H
  obtain ⟨γa, hγa⟩ := hon
  ihave %hau := isServerReadM_au false s E γr $$ Hr
  ihave #Hki : srvKVInvsU s E γr $$ [Hr]
  · iunfold isServerReadM at Hr
    icases Hr with ⟨%vr, Hr⟩
    iunfold srvReadFieldsAtM at Hr
    icases Hr with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hk, -⟩
    iexact Hk
  ihave #Hkv : srvKVInvs E γr $$ []
  · iunfold srvKVInvsU at Hki; icases Hki with ⟨#Hk, -⟩; iexact Hk
  iunfold srvKVInvs at Hkv
  icases Hkv with ⟨#Hkvi, -, #Hrl, #Htie, -⟩
  iunfold srvRevokeCtx at H
  icases H with ⟨#Hb, -, -, -, -⟩
  iunfold srvRevokeBuilt at Hb
  icases Hb with ⟨-, -, ⟨%stl, #Hauf⟩, -⟩
  ihave ⟨%st, #Hst, #HAS⟩ : ∃ st : GoInterface, srvAuthStoreAddr s ↦□ st ∗
      apply.isAuthStore st E.Pk E.f E.BkTie E.RD E.authMode E.RW $$ [Hr]
  · iunfold isServerReadM at Hr
    icases Hr with ⟨%vr, Hr⟩
    iunfold srvReadFieldsAtM at Hr
    icases Hr with ⟨-, -, -, -, -, -, -, #Has, #Hast, -⟩
    iexists vr.auth; iframe Has Hast
  icombine Hauf Hst gives %e0
  subst e0
  iexists stl
  iframe Hauf
  ihave #HEn := apply.isAuthStore_isAuthEnabled $$ HAS
  iintro !> %Φ !> HRD HΦ
  iapply wp_fupd
  iapply HEn $$ [HRD] [HΦ]
  · iexact HRD
  inext
  iintro %b ⟨HRD, #Hv⟩
  ihave #Hv' : auth.enabledVerdict (.on γa) b $$ [Hv]
  · rw [← hγa]; iexact Hv
  iunfold auth.enabledVerdict at Hv'
  icases Hv' with ⟨%i, %sa, #Hsa, %hb⟩
  imod authStateAt_disabled E γr γa i sa hγa hau $$ [$Hrl $Hkvi $Htie $Hsa] with %hen
  imodintro
  iapply HΦ
  iframe HRD
  iunfold auth.enabledVerdict
  ipureintro; rw [hb]; exact hen

/-- **At `au = false` the store never answers `IsAuthEnabled` `true`** (no-mode N3 m5a, 2026-12-06):
from the read view (the store at `.on γa`, `isServerReadM_authOn`; the KV invariants, whose
`au = false → noAuthEnable` keeps every admitted state disabled: `authStateAt_disabled`), a
`true` verdict no older than `n` is a contradiction. `checkLeaseLeases`' error answer. -/
theorem isServerReadM_enabledFrom_true (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (n : Nat) (hau : γr.kv.au = false) :
    isServerReadM (GF := GF) on s E γr ∗ auth.enabledVerdictFrom E.authMode n true ={⊤}=∗ False := by
  iintro ⟨#Hr, #Hv⟩
  ihave %hon := isServerReadM_authOn on s E γr $$ Hr
  obtain ⟨γa, hγa⟩ := hon
  ihave #Hki : srvKVInvsU s E γr $$ [Hr]
  · iunfold isServerReadM at Hr
    icases Hr with ⟨%vr, Hr⟩
    iunfold srvReadFieldsAtM at Hr
    icases Hr with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hk, -⟩
    iexact Hk
  ihave #Hkv : srvKVInvs E γr $$ []
  · iunfold srvKVInvsU at Hki; icases Hki with ⟨#Hk, -⟩; iexact Hk
  iunfold srvKVInvs at Hkv
  icases Hkv with ⟨#Hkvi, -, #Hrl, #Htie, -⟩
  ihave #Hv' : auth.enabledVerdictFrom (.on γa) n true $$ [Hv]
  · rw [← hγa]; iexact Hv
  iunfold auth.enabledVerdictFrom at Hv'
  icases Hv' with ⟨%j, %sa, #Hsa, %hb⟩
  imod authStateAt_disabled E γr γa j sa hγa hau $$ [$Hrl $Hkvi $Htie $Hsa] with %hen
  rw [← hb.2] at hen
  cases hen

/-- **The token gate's disabled half, of the read view** (no-mode N3 m5a, 2026-12-06): at the
deployment's auth setting `on` off, the store never answers `true` (`isServerReadM_enabledFrom_true`). -/
theorem isServerReadM_disabledGate (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢
      □ (⌜on = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) := by
  iintro #Hr
  ihave %hau := isServerReadM_au on s E γr $$ Hr
  iintro !> %hon %i #Hv
  subst hon
  iapply isServerReadM_enabledFrom_true false s E γr i hau $$ [$Hr $Hv]

/-- The request names' credential (`LeaseRevoke`'s). -/
theorem srvRevokeCtx_cred (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢ □ (|==> idCred ρ.ids 1) := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨-, -, -, #Hc, -⟩
  iexact Hc

/-- The server context's contract (`s.ctx`: `WithRoot`'s argument, `LeaseRevoke`'s). -/
theorem srvRevokeCtx_ctx (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γg : GoNames) :
    srvRevokeCtx (GF := GF) s E ρ γr γg ⊢
      ∃ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
        srvCtxAddr s ↦□ GoInterface.ok ctx ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗
        trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
        _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ∗
        _root_.Perennial.context.innerCancelCtx ctx cd := by
  iintro #H
  iunfold srvRevokeCtx at H
  icases H with ⟨-, -, -, -, Hc⟩
  iexact Hc

end defs

end EtcdGrove
end Perennial
