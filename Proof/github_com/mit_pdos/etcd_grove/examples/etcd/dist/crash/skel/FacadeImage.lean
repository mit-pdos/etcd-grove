/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the member-disk interface realized over K1's node, at every disk state, with
its laws (2) at an image, (3) and (5)** (design §1-§4; I-R, I-W, I-B, I-S, I-CU, I-F;
`robust/Facade.lean`'s `MemberDiskI`).

The disk at rest of a generation is one predicate for both of the facade's cases (`diskI`): concrete WAL and data
states `w`, `d` in their at-rest representations (`RestW L w`, `RestD L w d`, K3: the closed files of generation `L`), a
committed lower bound `Clb C` at which K1's stopped node `⟨C, αw w, αd d, none⟩` is `NodeInv` with no rename in flight,
and the facade's abstract state `ds` related (`RecRel`, K3: `rsOf`/`dataOf`) to K1's `recover`. K1's `recover_ok`
then gives what a restart reads: `fresh` with no `Save`, else an image whose backend is an `Img`.

- (3) `crash` (`imgR_crash`): the keep's member invariant (arm `R`), the WAL's keep and the data store crash
  (`member_crash`: K1's `NodeInv_of_slices_crash`), the at-rest representations move to the next generation
  (`restTransfer`, K3), and raft's crashed state becomes the next generation's protocol state at the recovered state
  (`protoCrash`, K3; it takes one later credit, for arm `R`'s raft part).
- (5) `restCrash` (`imgR_restCrash`): a disk at rest crosses a crash unchanged (K1: a stopped node's crash is the
  identity at rest; `restTransfer`, `protoRest`, K3).
- (2) `boot` at an image (`imgR_bootImage`): the restart's allocations: the data directory's ghost variable, the data
  store (`dataOpen`, K3), the receipts of the WAL's records and of `Create`'s index-0 record (`wal.go:181`; K1's
  `dbOK_zero`), the WAL's keep with raft's restart state and raft's handover (`walOpen`, K3, ledger K1; its crash law
  is the keep's), and arm `R` (`memberR_alloc_restartA`). At a fresh disk, (2) is K2-boot's (`bootFresh`, a hypothesis here: `imgR_boot`).

The K3 obligations are the fields of `ImgR.Specs`, each with the Go it reflects; `ImgR` holds the families they are
about. Defs tier: definitions, hypotheses and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.Facade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberBuiltK

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params DataAbs Data WalAbsG RS MOk WOk NodeInv recover dbOK MOk_addRec
  MOk_sub)

local notation "mhist" => Perennial.EtcdGrove.Skel.Model.hist

/-! ## K1 glue (pure) -/

section pure
variable {P : Params}

/-- **The WAL's slice from `NodeInv`** (I-W, I-S; the converse of K1's `NodeInv_of_slices` on the WAL's side, for the
history's records). -/
theorem WOk_of_NodeInv {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P}
    (h : NodeInv P ⟨C, w, d, none⟩) : WOk C w (allRecs (mhist w)) :=
  ⟨h.wf, fun σ hσ => ⟨h.iW σ hσ, fun j hj => mem_allRecs.2 ⟨σ, hσ, hj⟩⟩⟩

/-- An image is read only from a WAL with a `Save` (K1's `recover`). -/
theorem hist_ne_of_image {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {σ : RS P} {D : Data P}
    (h : recover P w d = some (.image σ D)) : mhist w ≠ [] := by
  rcases w with _ | ⟨md, H, m⟩
  · simp [recover] at h
  · intro hH
    simp only [Perennial.EtcdGrove.Skel.Model.hist] at hH
    subst hH
    simp [recover, Perennial.EtcdGrove.Skel.Model.allBlank_nil] at h

/-- An image is read only from a WAL whose history is not all blank (K1's `recover`; ledger 2026-12-11, "K1 reads an
all-blank WAL history as fresh"). -/
theorem notBlank_of_image {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {σ : RS P} {D : Data P}
    (h : recover P w d = some (.image σ D)) : ¬ Perennial.EtcdGrove.Skel.Model.allBlank P (mhist w) := by
  intro hb
  rcases w with _ | ⟨md, H, m⟩
  · simp [recover] at h
  · simp only [Perennial.EtcdGrove.Skel.Model.hist] at hb
    simp only [recover] at h
    rw [if_pos hb] at h
    cases h

end pure

/-! ## The realization's families and its K3 obligations -/

section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The families the realization is built from** (K3, each a component's representation):
- `K`: K1's view (`SkelK`: `Params`, `αw`, `αd`, `Clb`); `cl`, `id`: the member's cluster and id (raft's part);
- `RestW L w`, `RestD L w d`: the WAL's and the data directory's at-rest representation in generation `L` (I-W, I-B:
  the closed files; `R/WalStoreCrash`, `R/DataCrash`'s at-rest rows);
- `ProtoP L ds`: the protocol side at the facade's state `ds` (I-R: raft's `raftState … S ∗ nodeVacant`, the image
  facts); `ProtoX L w`: raft's crashed durable state over the WAL state `w`, before it is the next generation's;
- `RecRel ds m`: the facade's abstract state `ds` is K1's recovered `m` (K3: `rsOf`, `dataOf`);
- `WH L γw`: the WAL store's mark (K2-boot's `walHandedU γw`); `RH L γr`: raft's handover (I-R) at a name `γr` (a
  first start's is the cell's `γs`, shared with `PreR L γs`, so a realization can tell a fresh mark from a restart's,
  risk 4; a restart's is `walOpen`'s, ledger K1);
- `CodeW L γw γf`, `CodeD L γd γf`, `CodeR`: what the boot program gets at a restart (the open WAL, `walOpen`; the open
  backend, `dataOpen`; raft's restart input, `walOpen`, ledger K1), the first two at the data store's floor `γf` their
  certificates `SD L γd γf` are at (M9, ledger 2026-12-11); `CodeR L .fresh` is also the started node of a first start
  (`raftStart`, `bootstrap.go:677`);
- `CodeWF L γw γf h`, `CodeDF L γd γf bk`: what the code of a first start gets at the fresh keep's handover (`fresh_handover`, at the end of `NewServer`): the
  live WAL at the handle `h` `Create` returned (`bootstrap.go:894`) and the live data store at the backend `bk`
  `bootstrapBackend` returned (`bootstrap.go:103`), indexed by the handle (one meaning per name: `CodeW`/`CodeD` keep
  the restart's);
- `BuiltR L srv ρ E₀ lg γn idm lm γl`: the **crash-aware built member's rows**, of a restart and of a first start
  alike (restart walk G3; I-R, I-W, I-B, I-S, I-F; ledger 2026-12-11 "`builtI`'s `.image` arm", decision OK (E, #92);
  one row at both disk states since 2026-12-12, coordinator's decision on Start lead 7's point 1: a first start's
  handover runs at the end of `NewServer`, so the row `Start` takes is the same): what `NewServer`'s constructors
  build at a crash-aware restart (`bootstrap.go:52` `bootstrap`'s restart branch, then `etcdserver/server.go`
  `NewServer`, before `Start`), in place of the plain-mode `memberBuiltLK true …`, whose `isServerBuiltC` rows hold the
  full backend path a crash-aware restart lends to the open data store (the ledger entry's finding); `ImgR.IB`'s row at
  every disk state (`builtI`);
- `FW L`, `FD L`: the unborn stores' interfaces at a first start (`skel/Specs/BootOps.lean`; Tasks 1-2: I-W, I-F; I-B,
  I-F), whose crash parts a fresh boot keeps (`keepFresh`) and whose handles its code gets (`codeFresh`);
- `PreW L γw`, `PreD L γd`: the unborn stores' **pre-handover parts** (I-W, I-B, I-F; design §3 "the one-way
  handover", moved on 2026-12-11 from `Create`'s return to `EtcdServer.Start`, `server.go:531`, and on 2026-12-12 to
  the end of `NewServer`, before it: the raft loop that `Save`s and applies is started in `Start`, `server.go:601`
  `go s.run()` → `:805` `s.r.start(rh)` → `raft.go:182`):
  exclusive, timeless (`FreshSpecs.preT`), given by the stores' allocation (`FreshSpecs.alloc`), kept in the fresh
  keep's cell (`freshCell`) until the handover consumes them (`ImgR.walHandover.spec`, `ImgR.dataHandover.spec`,
  `FacadeFresh.lean`); the unborn stores' crash (`FreshSpecs.crashU`/`crashR`) takes them, so it is only ever claimed
  of a store not handed over (before any `Save` and any apply, `raft.go:252`, `:269`, `:276`, which run only in the
  goroutine `Start` starts);
- `PreR L γs`: raft's **pre-handover part** at the cell's name `γs` (I-R; raft `node.go` `StartNode` at `bootstrap.go:677`, inside `NewServer`,
  before `Start`): exclusive, timeless (`FreshSpecs.preRT`), given by `StartNode`'s handover (`ImgR.raftStart.spec`),
  kept in the cell beside `PreW`/`PreD` until the handover drops it; with raft's mark it crashes back to raft's
  initial state with the stores' crash (`FreshSpecs.crashRS`: nothing of raft is durable before the first `Ready` is `Save`d,
  `raft.go:276`);
- `Run L`: the generation's **per-run exclusive parts** for `NewServer` (I-N, I-B; `server.go:328`
  `idutil.NewGenerator`, a time-seeded generator: request ids unique per generation; `mvcc.New`'s fresh store log): at
  the cluster's maps, this generation's request-id key's entry, its wait token, its key fact at the store log and the
  store log's authority (`idWaitTokAt`, `idKeyFactAt`, `monoListAuthOwn`; row G2). Allocated by each generation's boot
  (`FreshSpecs.runAlloc`, law (2)), never kept across a crash (the start's share's copies are dropped by `first`);
- `rows L`: the member's kept rows (its directories, fixed functions of `cfg.DataDir`, `server/config/config.go:300-352`;
  its snapshot directory, `:309`; its raft bootstrap facts, I-R, raft `bootstrap.go:77`): persistent, carried by the
  protocol state `ProtoP` at `.fresh` (`FreshSpecs.protoOut`/`protoIn`, `FacadeFresh.lean`). -/
structure ImgR (GF : BundledGFunctors) where
  K : SkelK GF
  cl : Cluster
  id : w64
  RestW : GooseLocalGS GF → WalAbs → IProp GF
  RestD : GooseLocalGS GF → WalAbs → DA → IProp GF
  ProtoP : GooseLocalGS GF → MemberDur → IProp GF
  ProtoX : GooseLocalGS GF → WalAbs → IProp GF
  RecRel : MemberDur → Skel.Model.MemberDur K.P → Prop
  WH : GooseLocalGS GF → GName → IProp GF
  /-- **Raft's handover mark** (I-R; `bootstrap.go:677` `newRaftNode`, `node.go:271` `StartNode`; a restart's
  `RestartNode`, `bootstrap.go:675`), at the WAL store's name `γw` and the code's one-shot name: the lender of the
  WAL's history to raft's durability (`raftStart`, `crashRS`) needs the WAL store it lends from (lead's decision,
  2026-12-11, option (a)). -/
  RH : GooseLocalGS GF → GName → GName → IProp GF
  CodeW : GooseLocalGS GF → GName → GName → IProp GF
  CodeD : GooseLocalGS GF → GName → GName → IProp GF
  CodeR : GooseLocalGS GF → GName → MemberDur → IProp GF
  CodeWF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  CodeDF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  BuiltR : GooseLocalGS GF → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 → lease.Mode → GName → IProp GF
  FW : GooseLocalGS GF → WalUI GF
  FD : GooseLocalGS GF → DataUI GF
  PreW : GooseLocalGS GF → GName → IProp GF
  PreD : GooseLocalGS GF → GName → IProp GF
  PreR : GooseLocalGS GF → GName → IProp GF
  /-- **The WAL store's unlent evidence** (I-W, I-R; lead's decision (c''), 2026-12-11; `bootstrap.go:677-681`,
  `newRaftNode`): exclusive. The created WAL's empty history is lent to raft's durability only at `StartNode`, which
  takes raft's initial state out of the member; until then the two travel together (the member invariant's raft part
  `memberRaftU ∗ U`). Minted by the stores' allocation (`FreshSpecs.alloc`), taken by `StartNode`'s handover
  (`ImgR.raftStart.spec`), and by the created WAL's crash before it (`FreshSpecs.crashR`), which it shows unlent. -/
  U : GooseLocalGS GF → GName → IProp GF
  Run : GooseLocalGS GF → IProp GF
  rows : GooseLocalGS GF → IProp GF
  /-- The member's configuration (WAL r3's finding, lead 2026-12-11): the stores serve one member's directories, so
  their specs hold only at its `cfg` (Go calls the WAL package and the data store only at `cfg.WALDir()`/`cfg.DataDir`,
  `bootstrap.go:62-96`). The realization says which configurations are the member's; `bootstrap.specFresh` takes it. -/
  cfgOk : go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  /-- The run-level names the data store serves at (K3, data; the store's realization constants; G2 and the data
  helper's finding, lead 2026-12-11: `dataU.serverRows.law` must not range freely over them): the cluster `cl` its apply
  protocol's meta rows are at, the open's write-back budget `N` (`bootLeft N`), the snapshot directory's image predicate
  `img` (the network's) and its saved-indices map `γsd` (the member's `γ.snapLoc id`). Indexed by the generation `L`
  (facade r4, lead 2026-12-11): the network's image `srvImageM γ` depends on the generation's heap (`mvccImage`), so the
  store's image is per generation; across a crash the store transfers it (`srvImageM_gen`, `ImageOn.lean:116`). -/
  dataNamesOk : GooseLocalGS GF → Cluster → Nat → (w64 → backend.Data → IProp GF) → GName → Prop
  /-- **The certificates of the WAL's snapshot records** (I-S; C10 ruling (B), 2026-12-11, ledger: I-S is the data
  side's invariant): `SD L γd γf j` is what generation `L`'s WAL knows of its snapshot record at index `j`, at the data
  directory `γd` and the opened backend's durable-index floor `γf`: that the data store can restore it (its `.snap.db` saved, `rafthttp/http.go:279` `SaveDBFrom` before
  `:307` `Process` → `raft.go:257` `SaveSnap`; or the backend committed through `j`, `server.go:2140` `KV().Commit`
  before `:2158` `SaveSnap`). The WAL keep's crash law gives them for its records (`walKeep_crash.spec`) and the data
  store's crash law takes them (`dataStoreR_crash.spec`, which turns them into `dbOK`), so both are stated at the same
  `SD L γd γf` (`keepImg`, `freshCell`; their producers `walOpen`/`dataOpen`, `walHandover`/`dataHandover`). Indexed by
  the data directory's name and by `γf`, which the data store allocates at each open (`dataOpen`/`dataHandover`
  return it, `walOpen`/`walHandover` take it: etcd's `bootstrap()` opens the backend before the WAL,
  `bootstrapBackend` before `bootstrapWALFromSnapshot`; coordinator ruling 2026-12-11, kveq's seam). The intended
  instance is the dist's `srvSnapSd γd γf` (the WAL's snapshot hook `νk.sd`, raftcrash's `SDK`). -/
  SD : GooseLocalGS GF → GName → GName → Nat → IProp GF
  /-- **The crash's input to a running WAL's crash law** (I-W; R1, ledger 2026-12-11): `CrW L L' Q V'` is what the
  crash of generation `L` into `L'` (OS crash premise `Q`, new tree `V'`) gives the WAL's keep. A saved WAL's crashed
  state is decided by the OS crash (which unsynced tail survives, `walInv_crash`), so the keep's crash law
  (`walKeep_crash.spec`) takes it. The intended instance is the file system's crash rest with the next generation's
  `osInv`; `ImgR.Specs.crashW` gives it from those. -/
  CrW : GooseLocalGS GF → GooseLocalGS GF → (Fs.OsState → Fs.OsState → Prop) → Fs.Hist → IProp GF
  /-- **The data directory's share of the crash** (I-B, I-F; R1, ledger 2026-12-11): what the WAL area's crash, which
  consumes `CrW` whole, hands back (m1's `dataIn`, `compCrash_treeClosed`'s data rows). It carries the roots it is at
  and their tie to the data directory's (m1: `dataIn`'s `osSharedInv` of its roots at `L`, which fixes them to the
  generation's, `osSharedInv_roots`). The data store's crash law takes it (`ImgR.dataCrash`; ruling (A)), and at rest
  the data half of the at-rest transfer (`ImgR.Specs.restTransferD`). -/
  CrD : GooseLocalGS GF → GooseLocalGS GF → (Fs.OsState → Fs.OsState → Prop) → Fs.Hist → IProp GF
  /-- **The issuer's share of the crash** (I-N; ruling (A), 2026-12-11): what the crash of `L` into `L'` gives the data
  store's crash law of the request-id issuer's ghost state (the prefix invariants the data directory carries move with
  it). The intended instance is `idIssueCrashStart`; `ImgR.Specs.crashI` gives it from that. -/
  CrI : GooseLocalGS GF → GooseLocalGS GF → IProp GF
  /-- (I-W; G5, ledger cd51ae7529/5a7264a25f, E 7648647972) **The WAL's commit lower bounds, as the data store holds
  them**: `WLb L γf j` says the WAL's durable commit is at least `j`. The WAL keep's crash law bounds every crash's
  commit by it (`walKeep_crash.spec`'s post); the data store's crash law gives it for its renamed or provisional
  image (kveq's side). Indexed by the generation and by `γf`, the name both opens share (as `SD`). Intended instance
  (piece 4): the keep's commit bound through the one-shot cell `walPinF γf`, or the boot pin (`WB`). -/
  WLb : GooseLocalGS GF → GName → Nat → IProp GF
  /-- (I-W; G5 shape (B), ledger d772f26b3d, E 7648765170/7648772446) **The boot pin of the at-rest WAL**: `dataOpen`
  gives `WB L γf w` (persistent) at the WAL `w` it finds at rest; `walOpen` takes it at its own `w`, so its keep
  allocates its commit bound at `w`'s durable commit. Intended instance: kveq's `walBootPin γf w`. -/
  WB : GooseLocalGS GF → GName → WalAbs → IProp GF
  /-- (I-W; D25, ledger 2e65cb09e7c) **The right to set `WLb`'s slot at `γf`** (exclusive): the data store's open
  (`dataOpen`, `dataHandover`), which allocates `γf`, gives it; the WAL's (`walOpen`, `walHandover`), the generation's one
  keep, takes it and sets the slot to its own names, so `WLb L γf` names that keep. Intended instance:
  `walPinPend γf` (`skel/WalPinF.lean`). -/
  PinT : GooseLocalGS GF → GName → IProp GF
  /-- (I-S; ledger "T3 restart consumer", codex-1 #92 7677924839/7677958705/7678098866) **The non-return witness of the
  WAL at rest**: `NR L w` says that `w`'s `ReadAll` never returns at the incarnation the boot pin names (WAL lead 41's: a
  torn `Save` with a CRC-valid `Type`-0 record, `nonissues/etcd-wal-torn-type-revives-dangling-snapshot.md`), so a
  restart from it never reaches catch-up. The data store's crash law gives it in place of `WLb j` for a rename above the
  WAL's durable commit (`dataStoreR_crashN.spec`); the disk at rest carries `WDOk ∨ NR` (`diskI`); a returning `Open`
  refutes it. Persistent, nonblank and crash-stable (`ImgR.Specs`); it never yields a commit. -/
  NR : GooseLocalGS GF → WalAbs → IProp GF
  /-- (I-W; WAL lead 73, ledger "The slot pins the keep's list name", codex-1 #92 7680496759) **The generation's handed
  non-empty log, as the data store names it** (persistent in the real instance): the WAL keep's crash law turns it into
  a synced record of the crashed WAL (`walKeep_crash.spec`'s `HN` wand), and the data store's crash law takes that wand
  (`dataStoreR_crash.spec`), for its floor's running case. Named through the slot at `γf`, as `WLb L γf`. Intended
  instance: `walPinNz γf` (`skel/WalPinF.lean`). -/
  HN : GooseLocalGS GF → GName → IProp GF

variable (R : ImgR GF)

/-- (I-S; ledger "T3 restart consumer", "The walk") **The non-return witness at the generation's boot pin**: the WAL
`w0` that `dataOpen` pinned at `γf` (`WB L γf w0`) never returns from `ReadAll` (`NR L w0`). The born store's rename
and provenance bounds are `WLb L γf j ∨ NRB L γf` (a T3 rename lies above the WAL's durable commit); the restart walk
carries the same disjunction to `walR.toC.law`, whose realization refutes `NRB` at the returning `Open`. -/
def ImgR.NRB (L : GooseLocalGS GF) (γf : GName) : IProp GF :=
  iprop(∃ w0 : WalAbs, □ R.WB L γf w0 ∗ R.NR L w0)

/-- **The WAL keep's crash law at the realization** (K3; R1, ledger 2026-12-11): `walKeep_crash.spec` at generation
`L`'s certificates `SD`, for every crash of `L` into a generation `L'` of the deployment's Go context whose OS crash
meets W1: it takes the crash's input `CrW` and gives the next generation's at-rest WAL `RestW L' w'` with the data
directory's share `CrD` (raft's crashed state `ProtoX L w'` goes over by `protoCrash`).
(W77, ledger 2026-12-12, I-W) The keep's token is `£ 1 ∗ tokW`: the WAL's one later credit (raft's `rnDurInvK`, opened
by every real producer, `walKeep_crashK`) is supplied by the crash's budget (`imgR_crash`, `imgR_freshCrash`), since
`walOpen` and `walHandover.spec`, which return `tokW`, are ghost updates with no credit to put in it. -/
abbrev ImgR.walCrash (L : GooseLocalGS GF) (SD WLb : Nat → IProp GF) (HN : IProp GF) (WK tokW : IProp GF) : Prop :=
  ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
    L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    walKeep_crash.spec R.K SD WLb HN WK iprop(£ 1 ∗ tokW) (R.CrW L L' Q V') (R.CrD L L' Q V') (R.RestW L')
      (R.ProtoX L)

/-- **The data store's crash law at the realization** (K3; ruling (A), 2026-12-11, the data side's R1; kveq's ledger
entry): `dataStoreR_crash.spec` at generation `L`, for every crash of `L` into a generation `L'` of the deployment's Go
context whose OS crash meets W1 and bbolt's crash premise `BoltCrashDb` (kveq's amendment to (A), 2026-12-11: an
open backend's crash, `backend.dbCrash`, needs it; `etcdCQ`'s first conjunct): it takes the data directory's share of
the crash (`CrD`, what the WAL area's crash hands back) and the issuer's (`CrI`), and gives the next generation's
at-rest data `RestD L' w' d'` directly. -/
abbrev ImgR.dataCrash (L : GooseLocalGS GF) (γd : GName) (SD WLb : Nat → IProp GF) (HN : IProp GF) (DS tokD : IProp GF) : Prop :=
  ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
    L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    dataStoreR_crashN.spec R.K γd SD WLb (R.NR L) HN DS tokD iprop(R.CrD L L' Q V' ∗ R.CrI L L') (R.RestD L')

/-- **The disk at rest** (I-R … I-F at a stopped node; design §1 `recover`): both of the facade's cases. (I-S; ledger
"T3 restart consumer") K1's invariant holds at the stopped image (the proof-only provenance projected away,
`Model/StoppedImage.lean`), and the joint slice `WDOk` at the actual `d`, or the WAL's non-return witness `R.NR L w`. -/
def diskI (L : GooseLocalGS GF) (ds : MemberDur) : IProp GF :=
  iprop(∃ (w : WalAbs) (d : DA) (C : List R.K.P.Ent),
    ⌜NodeInv R.K.P ⟨C, R.K.αw w, {R.K.αd d with prov := none}, none⟩ ∧ (R.K.αd d).ren = none ∧
      ∃ m, recover R.K.P (R.K.αw w) (R.K.αd d) = some m ∧ R.RecRel ds m⌝ ∗
    (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d)⌝ ∨ R.NR L w) ∗
    R.K.Clb C ∗ R.RestW L w ∗ R.RestD L w d)

/-- **What a running generation keeps, booted at an image** (design §3; the facade's `keep`): the member invariant with
a receipt and the crash handler's token, the WAL's keep and the data store with their tokens, and their crash laws
(K3, proved of the allocated keep: `walOpen`, `dataOpen`). -/
def keepImg (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ (γw γd γf γc γt γa γr : GName) (k : Nat) (WK tokW DS tokD : IProp GF),
    ⌜Persistent WK ∧ Persistent DS ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW ∧
      ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗
    memberInvU R.K (R.RH L γw γr) (R.WH L γw) iprop(emp) iprop(emp) R.cl R.id γw γd γc γt γa ∗ snapAvailR γa k ∗ WK ∗ DS ∗
    token (GF := GF) γt ∗ tokW ∗ tokD)

/-- The fresh keep's handover cell's namespace (disjoint from `memberUN`). -/
abbrev freshCellN : Namespace := nroot .@ "etcdFreshCell"

/-- **Raft's handover mark in a fresh-booted member invariant** (I-R; raft `node.go:271` `StartNode`, `bootstrap.go:677`
`newRaftNode`): raft's mark `RH` with the StartNode token `γp`. The token is in the handover cell's pre-handover arm until
`StartNode`'s handover (`fresh_startNode`) swaps it for raft's pre-handover part `PreR` (with the code's one-shot token
`γs`). So a crash in the pre-handover arm that finds `RHf` finds `PreR` in the cell, and only then turns `RH` into
`raftState … init` (`FreshSpecs.crashRS`); a restart's `RH` (`walOpen`'s) has no `PreR`, so no law turns it into the
initial state (risk 4). -/
def RHf (L : GooseLocalGS GF) (γw γp γs : GName) : IProp GF := iprop(R.RH L γw γs ∗ token (GF := GF) γp)

/-- **The fresh keep's handover cell** (design §3, "the one-way handover", at the end of `NewServer`, before `EtcdServer.Start`; I-W,
I-B, I-R, I-S). Three arms:
* pre-handover (all of `bootstrap` and `NewServer`: `Create`, `StartNode`, the constructors' commits at the boot stage):
  the unborn stores' pre-handover parts `PreW`, `PreD` (their crash is `FreshSpecs.crashU`/`crashR`) and either the
  StartNode token `γp` (before `StartNode`) or raft's pre-handover part `PreR` with the code's one-shot token `γs`
  (after it, `fresh_startNode`; its crash is `FreshSpecs.crashRS`, with the stores');
* live (from the end of `NewServer` on, `fresh_handover`): the WAL's live keep `WK` (`walLiveInv`, design §3) and the data
  store's run-time representation `DS`, with their tokens and crash laws (`walKeep_crash.spec`, `dataStoreR_crash.spec`:
  the restart's `keepImg` has the same), the receipt of `Create`'s index-0 record (`wal.go:181`; it refutes arm `U` of
  the member invariant), and the code's handover token `γh`;
* crashed: `crashed ∗ token γl` (the crash handler's token).
Every `Save` (`raft.go:269-276`) and every apply (`raft.go:252`, I-L) runs in the goroutine `raftNode.start` starts
(`raft.go:182`), reached only from `Start` (`server.go:601`, `:805`), so after the first of them the cell is live and a crash goes through `member_crash` to the disk at an image (or fresh, if no
`Save` ran: K1's `recover_ok`). -/
def freshCell (L : GooseLocalGS GF) (γw γd γa γh γp γl γs : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  inv freshCellN iprop(
    (R.PreW L γw ∗ R.PreD L γd ∗ (token (GF := GF) γp ∨ R.PreR L γs ∗ token (GF := GF) γs)) ∨
    (∃ (γf : GName) (WK tokW DS tokD : IProp GF),
      ⌜Persistent WK ∧ Persistent DS ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW ∧
        ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗
      WK ∗ DS ∗ tokW ∗ tokD ∗ snapAvailR γa 0 ∗ token (GF := GF) γh) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := GF) γl))

instance freshCell_persistent (L : GooseLocalGS GF) (γw γd γa γh γp γl γs : GName) :
    Persistent (freshCell R L γw γd γa γh γp γl γs) := by
  unfold freshCell; infer_instance

/-- **What a running generation keeps, booted fresh** (design §2 "I-F, revised", §3; `bootstrap.go:52-158`, then
`NewServer` and `Start`): the member invariant (arm `U` until `Create`'s commit, arm `R` after; raft's mark `RHf`) with
the crash handler's token, the unborn stores' crash parts (`walInvU`, `dataInvU`), the handover cell (`freshCell`, with
the crash handler's token `γl`: pre-handover, or the live WAL and data keeps), the rows, and the cluster invariant
(raft's `nodeCrash` needs it). -/
def keepFresh (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ (γw γd γc γt γa γh γp γl γs : GName),
    memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ token (GF := GF) γt ∗
    (R.FW L).walInvU γw ∗ (R.FD L).dataInvU γd ∗ freshCell R L γw γd γa γh γp γl γs ∗ token (GF := GF) γl ∗
    R.rows L ∗ isCluster R.cl srvClusterN)

/-- **What a running generation keeps** (the facade's `keep`): booted at an image, or fresh. -/
def keepI (L : GooseLocalGS GF) : IProp GF := iprop(keepImg R L ∨ keepFresh R L)

/-- I-M, I-S. The member and its zero-index availability, at exactly the WAL
and data names that code opens. Both facts persist alongside the crash frame. -/
def memberReceipt (L : GooseLocalGS GF) (γw γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ (γr γc γt γa : GName),
    memberInvU R.K (R.RH L γw γr) (R.WH L γw) iprop(emp) iprop(emp) R.cl R.id γw γd γc γt γa ∗
    snapAvailR γa 0)

/-- **The boot program's side at an image** (consumed by the facade's (4) `newServer`, a hypothesis; the restart,
`bootstrap.go:847-891` and `RestartNode`, `:675`): the open WAL, the open backend, raft's restart state and the member receipt. Only a boot at
an image gives it (`imgR_bootImage`); at `.fresh` it is empty, so (4) at `.fresh` sees only `codeFresh`. -/
def codeImg (L : GooseLocalGS GF) : MemberDur → IProp GF
  | .image x => iprop(∃ γw γd γf : GName, R.CodeW L γw γf ∗ R.CodeD L γd γf ∗
      R.CodeR L γw (.image x) ∗ memberReceipt R L γw γd)
  | .fresh => iprop(False)

/-- **The boot program's side at a first start** (I-F, I-R; `bootstrap.go:52-158`, `newRaftNode` → `StartNode`): the
unborn stores' handles, the member invariant, the boot thread's share at the data's state (`bootPreU`), the handover
cell with the code's handover token `γh` (for `fresh_handover` at the end of `NewServer`) and its one-shot StartNode token `γs` (for
`fresh_startNode`), the armed vacancy (for `StartNode`), a registry, the generation's per-run parts (`Run`), the
rows. -/
def codeFresh (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ (γw γd γc γt γa γh γp γl γs γr : GName) (x : CrashNames) (d : DA),
    (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
    memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d ∗
    freshCell R L γw γd γa γh γp γl γs ∗ token (GF := GF) γh ∗ token (GF := GF) γs ∗
    nodeVacantA R.cl R.id x ∗ ghostMapAuth γr 1 (∅ : GMap Loc MemStorNamesRec) ∗ R.Run L ∗ R.rows L)

/-- **The boot program's side** (the facade's `code`), by the disk's state: at an image the restart's (`codeImg`), at a
first start `codeFresh` (2026-12-11: by `ds`, so (4) `newServer` at an image never sees a first start's code, nor at
`.fresh` a restart's). -/
def codeI (L : GooseLocalGS GF) : MemberDur → IProp GF
  | .image x => codeImg R L (.image x)
  | .fresh => codeFresh R L

/-- **The realization** (`robust/Facade.lean`'s `MemberDiskI`; the member's ghost name is unused: the names are
inside). -/
def ImgR.I : Robust.MemberDiskI GF where
  disk := fun _ L ds => diskI R L ds
  proto := fun _ L ds => R.ProtoP L ds
  keep := fun _ L => keepI R L
  code := fun _ L ds => codeI R L ds

/-- **The built member's row** (skeleton batch 3, L8; I-F, I-R, I-W, I-B, I-S; `examples/etcd/dist/server/server.go`
`MainLogger`: `NewServer` then `s.Start()`, `etcdserver/server.go:531`): the crash-aware rows `BuiltR`, **one row at
every disk state** (coordinator's decision on Start lead 7's point 1, 2026-12-12, "invariant first"). At an image they
are a restart's (restart walk G3, ledger 2026-12-11, decision OK (E, #92): the plain-mode row `memberBuiltLK true …
(2^48-1) false …` it replaces holds the full backend path, which a crash-aware restart lends to the open data store,
so (4) could not give it). At a first start they are the same row at the empty applied log (`FreshBuiltRF.lean`,
`builtRF_of_fresh`): the fresh keep's handover (`fresh_handover`, `FacadeFresh.lean`) runs at the end of `NewServer`,
after the constructors (`server.go:358-402`) and before `Start`, so `Start` takes no kit of the handover's inputs (the
row had one until 2026-12-12: the handover cell, the code's handover token, `Create`'s receipt, the WAL handle's and
the backend's handover parts). The boot window's closing (`bootClosed`, the data store's stage 2) is the data side's
fact about the row's store, carried inside the row's realization once the data store's two-share stage lands. -/
def builtI [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (L : GooseLocalGS GF) (_ds : MemberDur) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName) : IProp GF :=
  R.BuiltR L srv ρ E₀ lg γn idm lm γl

/-- **The realization with its built row** (skeleton batch 3, L8): `ImgR.I` with `builtO := builtI` (what (4)
`newServer` gives and (6) `start` consumes). -/
def ImgR.IB [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] : Robust.MemberDiskI GF :=
  { ImgR.I R with builtO := some (fun _ L ds => builtI R L ds) }

/-- **The K3 obligations** (each a component's spec over its representation; the Go each reflects):
- `restTransfer` (I-W, I-B; `Fs` crash: the closed files of generation `L0` are those of `L'`, through the file
  system's crash rest; `R/WalStoreCrash`'s and `R/DataCrash`'s at-rest crash).
  The rest predicates hold the names of generation `L0`, which is `L` in the deployment's Go context (`atCtx L`), and
  the next generation `L'` is in that context; the WAL area's invariant gives its contents up only against the
  crashing generation's `crashed` and its crash token (`WalFs.walInv`, `wal/Inv.lean:3589`; `walInv_crash`,
  `wal/Crash.lean:301`), which also needs the crash premise W1 (`etcdCQ`'s second half): the three premises of the WAL
  r5 finding (hSC, 2026-12-11; our spec gaps, not etcd's; `m1/RestTransfer.lean`'s `facadeI_restTransfer`);
- `crashW`, `crashI` (R1 and ruling (A), ledger 2026-12-11): the crash's inputs to a running member's crash laws
  (`imgR_runCrash`): the WAL keep's (`CrW`) from the file system's crash rest and the next generation's `osInv`, the
  issuer's share (`CrI`) from `idIssueCrashStart`;
- `restTransferD` (R1): the data half of `restTransfer`, the data directory at rest crossing the crash with the share
  the WAL area's crash hands back (`CrD`, the crash rest with the WAL's roots taken), at the same premises as
  `restTransfer` (a running member's data crosses by its own crash law since ruling (A));
- `protoCrash` (I-R; raft's `rnDurK_crash.law` and its `readyCrashEnter`; arm `R`'s raft part, `memberRaftU` if
  `StartNode` had not run, one later credit): raft's crashed state `ProtoX L w` (only a keep booted at an image holds
  it, `walOpen`'s crash law) is the next generation's protocol state at the state `m` K1 recovers from the crashed WAL
  `w` and data `d` (`recover`; risk 3 of `notes/crash-dev/obligations.md`: `m` is not free);
- `protoRest` (I-R): the protocol state crosses a crash at rest;
- `dataOpen` (I-B, I-L; the ghost open of the boot law, before the code runs, R6): at an image (the WAL at rest has a `Save` that wrote something, `¬ allBlank (mhist (αw w))`; its
  representation is handed back), at the member's committed bound `C` (`K.Clb C`, the born store's payload's: ledger
  2026-12-12, E #92), the data store over the member's other half, with its crash law, and the
  certificates `SD L γd γf` (at the floor `γf` it allocates) of the records `A` its K1 slice `MOk C (αd d) A` keeps (`dbOK`: the `.snap.db` files and the
  backend on disk, which the opened store certifies; C9, ledger 2026-12-11 "skeleton restart side of ruling (B)"). The
  code's own steps are not in it: `bootstrapBackend` at a restart (`bootstrap.go:322`) opens the backend and
  `recoverSnapshot` (`:525`) may replace it by the snapshot's `.snap.db` (`RecoverSnapshotBackend`, `:557`, a rename),
  both operations of the opened store the code runs (`CodeD`'s, at the record's certificate `SD`), not excluded;
- `walOpen` (I-W, I-R, I-S; `bootstrap.go:847-890`: `wal.Open`, `ReadAll`, the handover): at an image (the WAL has a
  `Save`), the WAL's keep with its crash law at the data store's certificates `SD L γd γf`, the store's mark, from the
  at-rest WAL, a committed bound with K1's slice `WOk C (αw w) A`, and the certificates of `A`'s records (`dataOpen`'s:
  the keep's slot holds every read's, C9's `walReadsCommitted_of_WOk`); and (I-R, I-CU; ledger K1, 2026-12-11) the
  protocol state at the image `x` K1 recovers from it (`recover … = some m`, `RecRel (.image x) m`): raft's restart state
  goes into the keep, which holds it with the I-CU tie until `RestartNode` (`bootstrap.go` `bootstrapRaftFromWAL`), so
  that a crash before then gives it back; out come raft's handover mark `RH` and the code's raft input `CodeR`. (Until
  K1 a separate field `raftOpen` gave `RH` and `CodeR`, with no channel to the keep.)
The fields used only at an image (`dataOpen`, `walOpen`, `protoCrash`) are premised on it (row F6 of
`notes/crash-dev/obligations.md`), so a realization whose disks never reach an image (the boot-only one,
`FacadeBootOnly.lean`) meets them vacuously. -/
structure ImgR.Specs [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] : Prop where
  /-- (I-S; ledger "T3 restart consumer") the non-return witness is persistent, -/
  nrPers : ∀ L w, Persistent (R.NR L w)
  /-- names a WAL with a record (a T3 rename follows a `Save` that wrote one; `armU_of_diskFresh`), read at the WAL's
  owner (`RestW`, which holds the flag's authority and its invariant; codex-1 7678860193: owner-side, `RestW` kept), -/
  nrBlank : ∀ L w, R.RestW L w ∗ R.NR L w ⊢
    R.RestW L w ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w))⌝
  /-- and survives a crash, at rest (`w' = w`) or of a running WAL (`walAbsCrashG`). -/
  nrCrash : ∀ (L L' : GooseLocalGS GF) (w w' : WalAbs), L'.goose_go_local_context = lctx →
    (w' = w ∨ Perennial.EtcdGrove.Skel.Model.walAbsCrashG (R.K.αw w) (R.K.αw w')) →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.NR L w -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ R.NR L' w'
  restTransfer : ∀ (L0 L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.RestW L0 w -∗ R.RestD L0 w d -∗ crashed (hC := L.goose_crashGS) -∗ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
      R.RestW L' w ∗ R.RestD L' w d
  crashW : ∀ (L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗ Fs.osInv (L := L') -∗
      R.CrW L L' Q V'
  crashI : ∀ (L L' : GooseLocalGS GF),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ R.CrI L L'
  restTransferD : ∀ (L0 L L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.RestD L0 w d -∗ R.CrD L L' Q V' -∗ crashed (hC := L.goose_crashGS) -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) ={⊤}=∗ R.RestD L' w d
  protoCrash : ∀ (L L' : GooseLocalGS GF) (w : WalAbs) (d : DA) (m : Skel.Model.MemberDur R.K.P) (γw γr : GName),
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoX L w -∗ ▷ (memberRaftU R.cl R.id ∨ R.RH L γw γr) -∗ £ 1 ={⊤}=∗ ∃ ds, ⌜R.RecRel ds m⌝ ∗ R.ProtoP L' ds
  protoRest : ∀ (L0 L L' : GooseLocalGS GF) (ds : MemberDur),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.ProtoP L0 ds -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ R.ProtoP L' ds
  dataOpen : ∀ (L : GooseLocalGS GF) (E : CoPset) (γd : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w)) → MOk C (R.K.αd d) A →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    -- ((B) step 1, ledger b9d1e926e61) K1's joint slice of the node at rest (I-S): the inherited provenance's `WLb`;
    -- (ledger "T3 restart consumer") or the WAL's non-return witness
    ⊢ (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d)⌝ ∨ R.NR L w) -∗ R.RestW L w -∗ R.RestD L w d -∗ R.K.Clb C -∗ dataAbsU (GF := GF) γd (1 : Qp).half d ={E}=∗
      R.RestW L w ∗ ∃ γf : GName, (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) ∗ □ R.WB L γf w ∗ R.PinT L γf ∗
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗ DS ∗ tokD ∗ R.CodeD L γd γf
  walOpen : ∀ (L : GooseLocalGS GF) (E : CoPset) (γd γf : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w)) → WOk C (R.K.αw w) A →
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m → R.RecRel (.image x) m →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.K.Clb C -∗ (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) -∗ R.WB L γf w -∗ R.PinT L γf -∗ R.ProtoP L (.image x) ={E}=∗
      ∃ γw γr WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW⌝ ∗
        R.WH L γw ∗ R.RH L γw γr ∗ WK ∗ tokW ∗ R.CodeW L γw γf ∗ R.CodeR L γw (.image x)
end real

/-! ## Arm `R`'s allocation at a pre-allocated receipt authority -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (K : SkelK GF)

/-- **The restart's entry into arm `R`, at an allocated authority** (I-B, I-S; `memberR_alloc_restart` with the
receipts minted first; until C10's ruling (B) the WAL's keep, which gives the store's mark arm `R` holds, took them). -/
theorem memberR_alloc_restartA (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd γa : GName) (E : CoPset)
    (d : DA) (C : List K.P.Ent) (A : GMap Nat Unit) (hM : MOk C (K.αd d) A.domList) :
    ⊢ dataAbsU (GF := GF) γd (1 : Qp).half d -∗ K.Clb C -∗ WH -∗ RH -∗ ghostMapAuth γa 1 A -∗
      (□ ∀ k, ⌜k ∈ A.domList⌝ → snapAvailR (GF := GF) γa k) ={E}=∗
      ∃ γc γt, memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa ∗ token (GF := GF) γt := by
  iintro Hd Hc Hwh Hrh Ha #Hr
  imod token_alloc (GF := GF) with ⟨%γc, Hc'⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  imod inv_alloc memberUN E (iprop(
      (∃ (w : WalAbs) (d : DA) (C : List K.P.Ent), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ K.Clb C ∗
        ⌜K.armU C w d⌝ ∗ ghostMapAuth γa 1 (∅ : GMap Nat Unit) ∗ FU ∗ (memberRaftU cl id ∗ RU)) ∨
      (∃ (d : DA) (A : GMap Nat Unit) (C : List K.P.Ent), dataAbsU γd (1 : Qp).half d ∗ ghostMapAuth γa 1 A ∗
        □ (∀ k, ⌜k ∈ A.domList⌝ → snapAvailR γa k) ∗ K.Clb C ∗
        ⌜Perennial.EtcdGrove.Skel.Model.MOk C (K.αd d) A.domList⌝ ∗ WH ∗
        token (GF := GF) γc ∗ ((memberRaftU cl id ∗ RU) ∨ RH)) ∨
      (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γt))) $$ [Hd Ha Hc Hwh Hrh Hc'] with #Hinv
  · inext; iright; ileft; iexists d, A, C; iframe Hd Ha Hr Hc Hwh Hc'
    isplitr
    · ipureintro; exact hM
    · iright; iexact Hrh
  imodintro
  iexists γc, γt
  iframe Ht
  unfold memberInvU; iexact Hinv

end alloc

/-! ## The laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable (R : ImgR GF) [hCP : ∀ C, Persistent (R.K.Clb C)] [hCT : ∀ C, Timeless (R.K.Clb C)]

/-- **(3) crash of a generation booted fresh** (K2-boot's, proved in `FacadeFresh.lean` as `imgR_freshCrash`): the
fresh keep, the credits and the crash resources give the next generation's disk at rest and protocol state. -/
abbrev ImgR.freshCrash.law [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist) (γm : GName),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ keepFresh R L -∗ £ Robust.crashCredits -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), diskI R L' ds' ∗ R.ProtoP L' ds')

/-- **(3) crash of a running member** (I-R … I-F; the restart's keep, and the fresh keep after its handover at
`Start`): the
member invariant (arm `R`, at a raft mark `RH'` that gives `RH`: `R.RH L` itself, or `RHf`), a receipt, the WAL's keep
and the data store with their tokens and crash laws, one credit and the crash resources give the next generation's
disk and protocol state. K1's `NodeInv_of_slices_crash` (through `member_crash`) and `recover_ok` at the crash,
`protoCrash` into the next generation (the WAL's and the data store's crash laws give their at-rest representations
there directly: R1, ruling (A)): `fresh` if no `Save` ran, else an image. -/
theorem imgR_runCrash (hS : R.Specs) (hcmp : Clb_cmp.law R.K.P R.K.Clb) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (L L' : GooseLocalGS GF) (V' : Fs.Hist) (hL : L.goose_go_local_context = lctx)
    (hL' : L'.goose_go_local_context = lctx) (γm : GName) (RH' RU' FU' : IProp GF) (γw γr : GName) (hRH : ⊢ RH' -∗ R.RH L γw γr)
    (γd γc γt γa : GName) (k : Nat) (SD WLb : Nat → IProp GF) (HN : IProp GF) (WK tokW DS tokD : IProp GF) [Persistent WK]
    [Persistent DS]
    (hW : letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
      walKeep_crash.spec R.K SD WLb HN WK tokW (R.CrW L L' Q V') (R.CrD L L' Q V') (R.RestW L') (R.ProtoX L))
    (hD : letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
      dataStoreR_crashN.spec R.K γd SD WLb (R.NR L) HN DS tokD iprop(R.CrD L L' Q V' ∗ R.CrI L L') (R.RestD L')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ memberInvU R.K RH' (R.WH L γw) RU' FU' R.cl R.id γw γd γc γt γa -∗ snapAvailR γa k -∗ WK -∗ DS -∗
      token (GF := GF) γt -∗ tokW -∗ tokD -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), diskI R L' ds' ∗ R.ProtoP L' ds' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro #Hm #Hk #HWK #HDS Ht HtW HtD Hlc1 #Hcr Hfs Hid Hos
  ihave HCW := hS.crashW L L' Q V' $$ Hfs Hos
  ihave HCI := hS.crashI L L' $$ Hid
  haveI := hS.nrPers L
  imod member_crash (hG := ⟨G, L⟩) R.K hcmp RH' (R.WH L γw) RU' FU' R.cl R.id γw γd γc γt γa k SD WLb WK tokW
    (R.CrW L L' Q V') (R.CrD L L' Q V') (R.CrI L L') (R.RestW L') (R.ProtoX L) DS tokD (R.RestD L') (R.NR L) (R.NR L')
    (fun w w' hw => hS.nrCrash L L' w w' hL' (.inr hw)) hW hD
    $$ Hm Hk HWK HDS Ht HtW HtD HCW HCI Hcr
    with ⟨%w', %d', %C, %hn, Hj, #HC, HRw', HRd', HP, Hr⟩
  obtain ⟨hinv, hren⟩ := hn
  obtain ⟨m, hm⟩ : ∃ m, recover R.K.P (R.K.αw w') (R.K.αd d') = some m := by
    by_cases hb : Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w'))
    · exact ⟨_, (Perennial.EtcdGrove.Skel.Model.stopped_image_recover hinv).1 hb⟩
    rcases hh : mhist (R.K.αw w') with _ | ⟨σ0, H0⟩
    · rw [hh] at hb; exact absurd Perennial.EtcdGrove.Skel.Model.allBlank_nil hb
    · obtain ⟨σ, hσ⟩ : ∃ σ, (mhist (R.K.αw w')).getLast? = some σ := by
        rw [hh]
        cases h : (σ0 :: H0).getLast? with
        | none => simp at h
        | some σ => exact ⟨σ, rfl⟩
      obtain ⟨D, hD', -⟩ := (Perennial.EtcdGrove.Skel.Model.stopped_image_recover hinv).2 σ hσ hb
      exact ⟨_, hD'⟩
  ihave Hr' : ▷ (memberRaftU R.cl R.id ∨ R.RH L γw γr) $$ [Hr]
  · inext
    icases Hr with (⟨Hr, -⟩ | Hr)
    · ileft; iexact Hr
    · iright; iapply hRH $$ Hr
  imod hS.protoCrash L L' w' d' m γw γr hm $$ HP Hr' Hlc1 with ⟨%ds, %hds, HP'⟩
  imodintro
  iexists γm, ds
  iframe HP'
  iunfold diskI
  iexists w', d', C
  iframe HC HRw' HRd' Hj
  ipureintro
  exact ⟨hinv, hren, m, hm, hds⟩

/-- **(3) crash of a running member, as a law** (`imgR_runCrash`'s statement, quantified): what the fresh keep's live
arm needs (`imgR_freshCrash`). At the restart's realization it is `imgR_runCrash` (`imgR_runCrash_law`, from
`ImgR.Specs` and the committed-log law); at the boot-only realization it holds vacuously (`ProtoX := False`). -/
abbrev ImgR.runCrash.law (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist) (γm : GName) (RH' RU' FU' : IProp GF) (γw γr : GName),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx → (⊢ RH' -∗ R.RH L γw γr) →
    ∀ (γd γc γt γa : GName) (k : Nat) (SD WLb : Nat → IProp GF) (HN : IProp GF) (WK tokW DS tokD : IProp GF), Persistent WK →
    Persistent DS →
    (letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
      walKeep_crash.spec R.K SD WLb HN WK tokW (R.CrW L L' Q V') (R.CrD L L' Q V') (R.RestW L') (R.ProtoX L)) →
    (letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
      dataStoreR_crashN.spec R.K γd SD WLb (R.NR L) HN DS tokD iprop(R.CrD L L' Q V' ∗ R.CrI L L') (R.RestD L')) →
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ memberInvU R.K RH' (R.WH L γw) RU' FU' R.cl R.id γw γd γc γt γa -∗ snapAvailR γa k -∗ WK -∗ DS -∗
      token (GF := GF) γt -∗ tokW -∗ tokD -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), diskI R L' ds' ∗ R.ProtoP L' ds'

theorem imgR_runCrash_law (hS : R.Specs) (hcmp : Clb_cmp.law R.K.P R.K.Clb) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') :
    ImgR.runCrash.law R Q :=
  fun L L' V' γm RH' RU' FU' γw γr hL hL' hRH γd γc γt γa k SD WLb HN WK tokW DS tokD _ _ hW hD =>
    imgR_runCrash R hS hcmp Q hQ L L' V' hL hL' γm RH' RU' FU' γw γr hRH γd γc γt γa k SD WLb HN WK tokW DS tokD hW hD

/-- **(3) crash** (the facade's `MemberDiskI.crash.law`; I-R … I-F): a restart's keep by `imgR_runCrash`, a fresh
boot's by `ImgR.freshCrash.law` (`imgR_freshCrash`, which goes through `imgR_runCrash` once the cell is live). -/
theorem imgR_crash (hS : R.Specs) (hcmp : Clb_cmp.law R.K.P R.K.Clb) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (hB : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (hFr : ImgR.freshCrash.law R Q) :
    Robust.MemberDiskI.crash.law (ImgR.I R) Q := by
  intro L L' V' γm hL hL'
  iintro Hk Hlc #Hcr Hfs Hid Hos
  simp only [ImgR.I]
  iunfold keepI at Hk
  icases Hk with (Hk | Hk)
  rotate_left
  · iapply hFr L L' V' γm hL hL' $$ Hk Hlc Hcr Hfs Hid Hos
  iunfold keepImg at Hk
  icases Hk with ⟨%γw, %γd, %γf, %γc, %γt, %γa, %γr, %k, %WK, %tokW, %DS, %tokD, %hsp, #Hm, #Hk, HWK, HDS, Ht, HtW, HtD⟩
  obtain ⟨hWKp, hDSp, hW, hD⟩ := hsp
  have hW := hW L' Q V' hL' hQ
  have hD := hD L' Q V' hL' hQ hB
  haveI := hWKp
  haveI := hDSp
  -- (W77) the budget: `crashCredits` = 5 = 1 (`protoCrash`) + 1 (the WAL keep's, `ImgR.walCrash`) + 3 unused
  ihave Hlc2 := lc_weaken 2 (by unfold Robust.crashCredits; omega) $$ Hlc
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc2 with ⟨Hlc1, HlcW⟩
  ihave HtW1 : iprop(£ 1 ∗ tokW) $$ [HlcW HtW]
  · iframe HlcW HtW
  iapply imgR_runCrash R hS hcmp Q hQ L L' V' hL hL' γm (R.RH L γw γr) iprop(emp) iprop(emp) γw γr (by iintro H; iexact H) γd γc γt γa k
    (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK iprop(£ 1 ∗ tokW) DS tokD hW hD $$ Hm Hk HWK HDS Ht HtW1 HtD Hlc1 Hcr Hfs Hid Hos

/-- **(5) restCrash** (the facade's `MemberDiskI.restCrash.law`): a disk at rest crosses a crash unchanged (K1: the
stopped node is at rest, its crash the identity; the files move by `restTransfer`, raft's state by `protoRest`). -/
theorem imgR_restCrash (hS : R.Specs) (C0 : MemberCl) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') :
    Robust.MemberDiskI.restCrash.law (ImgR.I R) C0 Q := by
  intro L L' V' hL hL'
  iintro - Hb Hlc #Hcr Hfs Hid Hos
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hb with Hb
  icases Hb with ⟨%γm, %ds, Hd, HP⟩
  simp only [ImgR.I]
  iunfold diskI at Hd
  icases Hd with ⟨%w, %d, %C, %hn, Hj, #HC, HRw, HRd⟩
  imod hS.protoRest (atCtx L) L L' ds $$ HP Hcr with HP'
  imod hS.restTransfer (atCtx L) L L' Q V' w d rfl hL' hQ $$ HRw HRd Hcr Hfs Hid Hos with ⟨HRw', HRd'⟩
  ihave Hj' : |={⊤}=> (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d)⌝ ∨ R.NR L' w) $$ [Hj]
  · icases Hj with (%hwd | Hn)
    · imodintro; ileft; ipureintro; exact hwd
    · imod hS.nrCrash (atCtx L) L' w w hL' (.inl rfl) $$ Hn Hcr with Hn'
      imodintro; iright; iexact Hn'
  imod Hj' with Hj'
  imodintro
  iexists γm, ds
  iframe HP'
  iunfold diskI
  iexists w, d, C
  iframe HC HRw' HRd' Hj'
  ipureintro; exact hn

/-- **(2) boot at an image** (the facade's `MemberDiskI.boot.law`, image case; I-B, I-S, I-W, I-R; the restart,
`bootstrap.go:73-76`, then `bootstrapBackend`, `bootstrapWALFromSnapshot`'s `Open`, `bootstrapRaftFromWAL`): the
allocations listed in the module's docstring. The receipts are those of the WAL's records and `Create`'s index-0
record (K1's `MOk_of_NodeInv` (ours), `MOk_addRec` with `dbOK_zero`). -/
theorem imgR_bootImage (hS : R.Specs) (L : GooseLocalGS GF) (x : DiskImage) (E : CoPset)
    (himg : ∀ m, R.RecRel (.image x) m → ∃ σ D, m = .image σ D) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ diskI R L (.image x) -∗ R.ProtoP L (.image x) ={E}=∗ codeI R L (.image x) ∗ keepI R L := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro Hd HP
  iunfold diskI at Hd
  icases Hd with ⟨%w, %d, %C, %hn, Hj, #HC, HRw, HRd⟩
  obtain ⟨hinv, hren, m, hm, hrel⟩ := hn
  obtain ⟨σ, D, rfl⟩ := himg m hrel
  have hne : ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (mhist (R.K.αw w)) := notBlank_of_image hm
  -- the receipts: the WAL's records and `Create`'s index 0
  let L0 := allRecs (mhist (R.K.αw w)) ++ [0]
  -- (I-S) `MOk` does not read the provenance: the stopped image's slice is the actual `d`'s
  have hM0 : MOk C (R.K.αd d) (allRecs (mhist (R.K.αw w))) :=
    MOk_of_NodeInv R.K (d := {R.K.αd d with prov := none}) hinv hne hren
  have hM : MOk C (R.K.αd d) L0 :=
    MOk_addRec hM0 (Perennial.EtcdGrove.Skel.Model.dbOK_zero _)
      (fun k hk => by simp [hren] at hk)
  have hW : WOk C (R.K.αw w) L0 :=
    Perennial.EtcdGrove.Skel.Model.WOk_sup (fun j hj => List.mem_append_left _ hj) (WOk_of_NodeInv hinv)
  -- the data directory's ghost variable and the data store
  imod ghostVar_alloc (GF := GF) d with ⟨%γd, Hdv⟩
  icases (ghostVar_split_half (GF := GF) γd 1 d).1 $$ Hdv with ⟨Hd1g, Hd2g⟩
  ihave Hd1 : dataAbsU (GF := GF) γd (1 : Qp).half d $$ [Hd1g]
  · iunfold dataAbsU; iexact Hd1g
  ihave Hd2 : dataAbsU (GF := GF) γd (1 : Qp).half d $$ [Hd2g]
  · iunfold dataAbsU; iexact Hd2g
  imod hS.dataOpen L E γd w d C L0 hne hM $$ Hj HRw HRd HC Hd1 with ⟨HRw, %γf, #HSD, #HWB, HPT, %DS, %tokD, %hDS, HDS, HtD, HcD⟩
  -- the receipts' authority
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γa, Ha⟩
  ihave #Hr0 : (□ ∀ k, ⌜k ∈ (∅ : GMap Nat Unit).domList⌝ → snapAvailR (GF := GF) γa k) $$ []
  · iintro !> %x %hx
    have := (GMap.mem_dom_list _ x).1 hx
    simp at this
  imod mint_list γa L0 ∅ $$ Ha Hr0 with ⟨%A, Ha, #Hr, %hA⟩
  have hL : ∀ x, x ∈ A.domList ↔ x ∈ L0 := by
    intro x; rw [hA x]
    constructor
    · rintro (h | h)
      · have := (GMap.mem_dom_list _ x).1 h; simp at this
      · exact h
    · exact .inr
  -- the WAL's keep, raft's handover, arm `R`
  imod hS.walOpen L E γd γf w d C L0 x (.image σ D) hne hW hm hrel $$ HRw HC HSD HWB HPT HP with
    ⟨%γw, %γr, %WK, %tokW, %hWK, HWH, HRH, HWK, HtW, HcW, HcR⟩
  imod memberR_alloc_restartA R.K (R.RH L γw γr) (R.WH L γw) iprop(emp) iprop(emp) R.cl R.id γw γd γa E d C A
      (MOk_sub (fun x hx => (hL x).1 hx) hM) $$ Hd2 HC HWH HRH Ha Hr with ⟨%γc, %γt, #Hm, Ht⟩
  ihave #H0 : snapAvailR (GF := GF) γa 0 $$ []
  · iapply Hr; ipureintro; exact (hL 0).2 (List.mem_append_right _ (by simp))
  imodintro
  isplitl [HcW HcD HcR]
  · simp only [codeI, codeImg]
    iexists γw, γd, γf
    iframe HcW HcD HcR
    iunfold memberReceipt
    iexists γr, γc, γt, γa
    iframe Hm H0
  · iunfold keepI; ileft; iunfold keepImg
    iexists γw, γd, γf, γc, γt, γa, γr, 0, WK, tokW, DS, tokD
    iframe Hm H0 HWK HDS Ht HtW HtD
    ipureintro
    exact ⟨hWK.1, hDS.1, hWK.2, hDS.2⟩

/-- **(2) boot at an image, as the facade's law reads it** (its other premises, the package and cluster facts and the
node's boot fact, are not needed at an image; the credits are not used). -/
theorem imgR_bootImageLaw [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (hS : R.Specs) (C0 : MemberCl) (id : w64) (L : GooseLocalGS GF) (γm : GName) (x : DiskImage)
    (himg : ∀ m, R.RecRel (.image x) m → ∃ σ D, m = .image σ D) :
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C0.γ C0.γk C0.issued C0.cnt C0.wn C0.fs C0.gen -∗
      nodeBootG C0.γ.cl srvClusterN C0.ps C0.ctxs id C0.bl -∗
      (ImgR.I R).disk γm L (.image x) -∗ (ImgR.I R).proto γm L (.image x) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑Robust.memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (ImgR.I R).code γm L (.image x) ∗ (ImgR.I R).keep γm L) := by
  iintro - - - Hd HP - Hnc
  simp only [ImgR.I]
  imod imgR_bootImage R hS L x (⊤ \ ↑Robust.memberRobustN) himg $$ Hd HP with ⟨Hc, Hk⟩
  imodintro
  iframe Hnc Hc Hk

/-- **(2) boot** (the facade's `MemberDiskI.boot.law`): at an image, `imgR_bootImageLaw`; at a fresh disk, K2-boot's
fresh path (`hFresh`, the law's text at `.fresh` over this realization). `hRel`: the facade's image is K1's image
(K3, `RecRel`). -/
theorem imgR_boot [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (hS : R.Specs) (C0 : MemberCl) (id : w64)
    (hRel : ∀ x m, R.RecRel (.image x) m → ∃ σ D, m = .image σ D)
    (hFresh : ∀ (L : GooseLocalGS GF) (γm : GName),
      letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
      (⊢ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
        etcdstart.clusterFacts C0.γ C0.γk C0.issued C0.cnt C0.wn C0.fs C0.gen -∗
        nodeBootG C0.γ.cl srvClusterN C0.ps C0.ctxs id C0.bl -∗
        (ImgR.I R).disk γm L .fresh -∗ (ImgR.I R).proto γm L .fresh -∗ £ 4 -∗
        notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑Robust.memberRobustN}=∗
        notCrashed (hC := L.goose_crashGS) ∗ (ImgR.I R).code γm L .fresh ∗ (ImgR.I R).keep γm L)) :
    Robust.MemberDiskI.boot.law (ImgR.I R) C0 id := by
  intro L γm ds
  cases ds with
  | fresh => exact hFresh L γm
  | image x => exact imgR_bootImageLaw R hS C0 id L γm x (hRel x)

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
