/-
**What `NewServer` leaves for serving** (D19g (b), 2026-10-18): the row of `NewServer.spec`'s
postcondition that `v3rpc.Server`'s premises (`grpcCfgOk`, the progress interval's field) and
`etcd_kv_started`'s request slots (`etcdGrpcSlot`) are derived from, with `Start`'s
postcondition (`v3rpc/ServeFromStart.lean`). Lean-first (no Rocq counterpart).

* `srvServeCfg s cfg` (persistent): the configuration fields `v3rpc.Server` and its callees read
  that `srvBuilt` does not hold (`Logger`, `QuotaBackendBytes`, `MaxTxnOps`,
  `WarningUnaryRequestDuration`, `Metrics`, `EnableDistributedTracing`, `TracerOptions`,
  `MaxConcurrentStreams`, and since J8a-3 `WatchProgressNotifyInterval`), at `cfg`'s values,
  read-only.
* `srvServeBuilt s E cfg`: those, the KV field as the watchable store `NewServer` built
  (`srvServeFacts`), a reader slot of `bemu` (`v3rpc.Server`'s) and `Start`'s two reader slots of
  `lgMu`. (Until per-type stage B3, 2026-11-11, also `K` reader slots each of `leadTimeMu`,
  `lgMu`, the auth store (`E.RD`), `bemu` and the store's reader tokens, one per request slot: the
  gRPC runs now borrow them from the server's run pools, `srvRunPool`.)
  (Until J8a-3, 2026-11-01, also the progress interval's field, owned: `NewWatchServer` wrote it;
  the fork's `NewWatchServer` keeps the adjusted interval local, and the field is read-only in
  `srvServeCfg`.)
* `replicate_takeN`, `replicate_sepL`: splitting and pairing replicated resources.
* (Per-type stage B2, 2026-11-11, r5 §3.2-§3.3 and §4.2) `srvServeStock s E`: the raw stocks
  `NewServer` hands out beside `srvServeBuilt` (the revocation's built part, `srvRevokePoolN`
  store tokens with `bemu` slots); `srvRunReadStock`, the read loop's
  share; the gRPC run pool `srvRunPool` (level 3), built from both (`srvRunPool_init`) at the serve step
  in process, and at `Start`, in the dist line (#85 S3, 2026-12-05: `etcdstart.memberUpL*` hold it, so that
  the peer server's routes borrow from it too).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `n` of `M ≥ n` copies of `P`. -/
theorem replicate_takeN (P : IProp GF) (n M : Nat) (h : n ≤ M) :
    ([∗list] _x ∈ List.replicate M (), P) ⊢
      ([∗list] _x ∈ List.replicate n (), P) ∗ [∗list] _x ∈ List.replicate (M - n) (), P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = n + m := ⟨M - n, by omega⟩
  rw [← List.replicate_append_replicate, Nat.add_sub_cancel_left]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H1, H2⟩
  iframe H1 H2

/-- Each of `n` copies of `P` gives `Q`. -/
theorem replicate_mono (P Q : IProp GF) (n : Nat) (h : P ⊢ Q) :
    ([∗list] _x ∈ List.replicate n (), P) ⊢ [∗list] _x ∈ List.replicate n (), Q := by
  induction n with
  | zero => iintro -; rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil.2; itrivial
  | succ n ih =>
    rw [List.replicate_succ]
    iintro HP
    icases BigSepL.bigSepL_cons.1 $$ HP with ⟨HP1, HP⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [HP1]
    · iapply h $$ HP1
    · iapply ih $$ HP

/-- `n` copies of `P` and `n` of `Q` are `n` of `P ∗ Q` (as `InvBoot`'s `replicate_sep`). -/
theorem replicate_pair (P Q : IProp GF) (n : Nat) :
    ([∗list] _x ∈ List.replicate n (), P) ∗ ([∗list] _x ∈ List.replicate n (), Q) ⊢
      [∗list] _x ∈ List.replicate n (), iprop(P ∗ Q) :=
  BigSepL.bigSepL_sep_eqv.2

/-- **The per-slot share of the server's live flag `E.γlv`** (`/version` Stage C): half of the live flag divided
equally among the `srvRevokePoolN` slots of `srvVerPool`, so that gathering every slot back at `srvStopReaders_intro`
reconstructs `(1 : Qp).half`, which joins `srvBeOwn`'s `(1 : Qp).half` into `1` for `Cleanup`. -/
def lvPoolShare : Qp :=
  Qp.divide_even (1 : Qp).half srvRevokePoolN (by unfold srvRevokePoolN backend.rdPoolN; omega)

/-- `q` and `n` shares `s` of a `dghostVar`, as one share (mirrors `backend.bOpen_rep`). -/
theorem dghostVar_rep {A : Type _} [Pos.Countable A] (γ : GName) (v : A) (q s : Qp) : ∀ n : Nat,
    dghostVar (GF := GF) γ (DFrac.own (backend.qpRep q s n)) v ⊣⊢
      dghostVar γ (DFrac.own q) v ∗ [∗list] _x ∈ List.replicate n (), dghostVar γ (DFrac.own s) v
  | 0 => by
    simp only [backend.qpRep, List.replicate]
    constructor
    · iintro H; iframe H; iapply BigSepL.bigSepL_nil.2; itrivial
    · iintro ⟨H, -⟩; iexact H
  | n + 1 => by
    simp only [List.replicate]
    have hadd := (dghostVar_fractional (GF := GF) γ v).fractional (backend.qpRep q s n) s
    refine hadd.trans ?_
    constructor
    · iintro ⟨H, Hs⟩
      icases (dghostVar_rep γ v q s n).1 $$ H with ⟨Hq, Hr⟩
      iframe Hq
      iapply BigSepL.bigSepL_cons.2
      iframe Hs Hr
    · iintro ⟨Hq, Hr⟩
      icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨Hs, Hr⟩
      iframe Hs
      iapply (dghostVar_rep γ v q s n).2
      iframe Hq Hr

/-- Half of `γ` split into `srvRevokePoolN` equal shares `lvPoolShare` (and reassembled). -/
theorem dghostVar_half_rep (γ : GName) (v : Bool) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) v ⊣⊢
      [∗list] _x ∈ List.replicate srvRevokePoolN (), dghostVar γ (DFrac.own lvPoolShare) v := by
  have hpos : 1 ≤ srvRevokePoolN := by unfold srvRevokePoolN backend.rdPoolN; omega
  have hsum : backend.qpRep lvPoolShare lvPoolShare (srvRevokePoolN - 1) = (1 : Qp).half := by
    apply Subtype.ext
    rw [backend.qpRep_val]
    have hN : ((srvRevokePoolN : Nat) : Rat) ≠ 0 := by
      exact_mod_cast (show srvRevokePoolN ≠ 0 by omega)
    have hsub : (((srvRevokePoolN - 1 : Nat) : Rat)) = (srvRevokePoolN : Rat) - 1 := by
      have : (srvRevokePoolN - 1) + 1 = srvRevokePoolN := by omega
      have hcast : (((srvRevokePoolN - 1 : Nat) : Rat)) + 1 = (srvRevokePoolN : Rat) := by
        exact_mod_cast this
      grind
    rw [hsub]
    simp only [lvPoolShare, Qp.val_divide_even, Qp.val_half]
    grind
  have hr := dghostVar_rep (GF := GF) γ v lvPoolShare lvPoolShare (srvRevokePoolN - 1)
  rw [hsum] at hr
  have hrep : List.replicate srvRevokePoolN () = () :: List.replicate (srvRevokePoolN - 1) () := by
    cases h : srvRevokePoolN with
    | zero => omega
    | succ k => simp [List.replicate]
  rw [hrep]
  constructor
  · iintro H; iapply BigSepL.bigSepL_cons.2; iapply hr.1 $$ H
  · iintro H; iapply hr.2; iapply BigSepL.bigSepL_cons.1 $$ H

end lemmas

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The configuration fields `v3rpc.Server` reads that `srvBuilt` does not hold** (persistent;
see the file header); (2026-10-31) the transaction budget within protobuf's recursion limit
(`v3rpc.maxTxnOpsOk`, `NewServer`'s configuration premise); (J8a-3) the progress interval. -/
def srvServeCfg (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"Logger" ↦□ cfg.Logger' ∗
    srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ cfg.QuotaBackendBytes' ∗
    srvCfgFieldAddr s go!"MaxTxnOps" ↦□ cfg.MaxTxnOps' ∗
    ⌜v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps')⌝ ∗
    srvCfgFieldAddr s go!"WarningUnaryRequestDuration" ↦□ cfg.WarningUnaryRequestDuration' ∗
    srvCfgFieldAddr s go!"Metrics" ↦□ cfg.Metrics' ∗
    srvCfgFieldAddr s go!"EnableDistributedTracing" ↦□ cfg.EnableDistributedTracing' ∗
    srvCfgFieldAddr s go!"TracerOptions" ↦□ cfg.TracerOptions' ∗
    srvCfgFieldAddr s go!"MaxConcurrentStreams" ↦□ cfg.MaxConcurrentStreams' ∗
    srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ cfg.WatchProgressNotifyInterval')

instance srvServeCfg_persistent (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Persistent (srvServeCfg (GF := GF) s cfg) := by
  unfold srvServeCfg; infer_instance

/-- **The facts `NewServer` leaves for serving** (persistent): the KV field as the watchable
store it built (strict M1, 2026-11-06: the API's handle, `srvWatchBuilt`'s; until then
`mvcc.isWatchableStore wsl E.s γ`), and the configuration fields `srvServeCfg`. -/
def srvServeFacts (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop((∃ wsl : Loc,
      srvKVAddr s ↦□ (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #wsl : GoInterface) ∗
      ⌜E.kv = interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #wsl⌝ ∗
      □ mvcc.api.isMvcc E.kv E.γ) ∗
    srvServeCfg s cfg)

instance srvServeFacts_persistent (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Persistent (srvServeFacts (GF := GF) s E cfg) := by
  unfold srvServeFacts; infer_instance

/-- (J8a-3) **The progress interval's field, read-only** (`v3rpc.Server`'s premise). -/
theorem srvServeFacts_interval (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    srvServeFacts (GF := GF) s E cfg ⊢
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ cfg.WatchProgressNotifyInterval' := by
  iintro #H
  iunfold srvServeFacts at H
  icases H with ⟨-, #H⟩
  iunfold srvServeCfg at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, #H⟩
  iexact H

/-- **What `NewServer` leaves for serving** (see the file header). -/
def srvServeBuilt (s : Loc) (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    IProp GF :=
  iprop(srvServeFacts s E cfg ∗ srvBemuReader s ∗ srvLgReader s ∗ srvLgReader s)

/-- **The serving stocks `NewServer` hands out raw** (per-type stage B2, 2026-11-11; r5 §3.2 and
§4.2): the revocation's built part (`srvRevokeBuilt`, persistent: the inner pool `I` of
`leadTimeMu` and `E.RD` a gRPC run borrows at level 2, `srvRevokeBuilt_innerBorrow`, and `raftPool`
at level 1, `srvRevokeBuilt_raftPool`); and `srvRevokePoolN` copies of a store reader token with a
reader slot of `bemu`, the raw stock the gRPC run pool is made of (`srvRunPool_init`, at the serve
step: r5's D6, so that a member that never serves returns the store's tokens to its stop,
`srvStopReaders_intro`). (Until stage B3 also `Start`'s two `lgMu` reader slots, now in
`srvServeBuilt`.) -/
def srvServeStock (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvRevokeBuilt s E ∗
    ([∗list] _x ∈ List.replicate srvRevokePoolN (),
      iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReader s)) ∗
    ([∗list] _x ∈ List.replicate srvRevokePoolN (),
      iprop(srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false)))

/-- **The read loop's reader slots a started member keeps for its gRPC runs** (per-type stage B2,
r5 §3.2's row `readMu`): `srvRevokePoolN` of them, the run pool's other raw stock
(`srvRunPool_init`), carved from `start`'s by `etcdstart`'s `memberUp`. -/
def srvRunReadStock (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate srvRevokePoolN (), srvReadReader s γr)

/-- The gRPC run pool's namespace. -/
def srvRunN : Namespace := nroot .@ "srvRun"

/-- The `/version` live-`bemu` pool's namespace (`/version` Stage C). -/
def srvVerN : Namespace := nroot .@ "srvVer"

/-- **The `/version` route's live-`bemu` pool** (`/version` Stage C; level 3; persistent): a named `bemu` reader slot
paired with a share of the server's live flag `E.γlv = false` (refuting `bemuP`'s closed case so `StorageVersion`
always sees an open backend). Borrowed with level 3 of the request's thread token, leaving level 0 free for the
backend's `rdPool`. Built alongside `srvRunPool` from `srvServeStock`. -/
def srvVerPool (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvVerN 3 γ
    iprop(srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false))

instance srvVerPool_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvVerPool (GF := GF) s E) := by
  unfold srvVerPool; infer_instance

/-- **The gRPC run pool** (per-type stage B2, r5 §3.3: level 3; persistent): a store reader token,
a reader slot of the read loop's lock and one of `bemu`, which a KV or lease run (and the watch
loops) borrows with level 3 of its thread token (`threadPool.borrowL`). Built from the raw stocks
(`srvRunPool_init`: r5's D6) at the serve step in process, and at `Start` in the dist line (#85 S3:
`etcdstart.wp_Start_builtL` and its variants, for `memberUpL*`, whose peer routes borrow from it). Not sealed: the gRPC adapters are generic in the
pools (r5 §3.4). -/
def srvRunPool (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvRunN 3 γ
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s))

instance srvRunPool_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvRunPool (GF := GF) s E γr) := by
  unfold srvRunPool; infer_instance

end defs

section runPool
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The revocation's built part, out of the raw stocks** (persistent; the stock kept): what a gRPC
run borrows the inner pool `I` from at level 2 (`srvRevokeBuilt_innerBorrow`) and `raftPool` at
level 1 (`srvRevokeBuilt_raftPool`). -/
theorem srvServeStock_built (s : Loc) (E : apply.AEnv GF) :
    srvServeStock (GF := GF) s E ⊢ srvRevokeBuilt s E ∗ srvServeStock s E := by
  iintro Hst
  iunfold srvServeStock at Hst
  icases Hst with ⟨#Hb, Hp, Hv⟩
  iframe Hb
  iunfold srvServeStock
  iframe Hb Hp Hv

/-- **The gRPC run pool and `/version` live-`bemu` pool, from the raw stocks** (per-type stage B2, r5 §3.3;
`/version` Stage C): `threadPool.initL` at level 3 over `srvServeStock`'s stocks and `srvRunReadStock`; the bound
`threadBound GF ≤ srvRevokePoolN + 1` from the built part (`srvRevokeBuilt_bound`). The built part comes back. -/
theorem srvRunPool_init (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Em : CoPset) :
    srvServeStock (GF := GF) s E ∗ srvRunReadStock s γr ⊢
      |={Em}=> srvRunPool s E γr ∗ srvVerPool s E ∗ srvRevokeBuilt s E := by
  iintro ⟨Hst, Hrd⟩
  iunfold srvServeStock at Hst
  icases Hst with ⟨#Hb, Hp, Hv⟩
  ihave %Hbd := srvRevokeBuilt_bound s E $$ Hb
  iunfold srvRunReadStock at Hrd
  -- (paired at the elements' own forms, then rearranged element by element: no bare `iframe`
  -- over these `srvRevokePoolN`-long lists)
  ihave Hpr := replicate_pair iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReader s)
    (srvReadReader s γr) srvRevokePoolN $$ [Hp Hrd]
  · isplitl [Hp]
    · iexact Hp
    · iexact Hrd
  ihave Hpr := replicate_mono
    iprop((mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReader s) ∗ srvReadReader s γr)
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) srvRevokePoolN
    (by iintro ⟨⟨H1, H2⟩, H3⟩; iframe H1 H2 H3) $$ Hpr
  imod threadPool.initL srvRunN 3
      iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) Em srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hpr with ⟨%γ, #Hpool⟩
  imod threadPool.initL srvVerN 3
      iprop(srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false) Em srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hv with ⟨%γv, #Hvpool⟩
  imodintro
  isplitr
  · iunfold srvRunPool
    iexists γ
    iexact Hpool
  isplitr
  · iunfold srvVerPool
    iexists γv
    iexact Hvpool
  iexact Hb

end runPool

end EtcdGrove
end Perennial
