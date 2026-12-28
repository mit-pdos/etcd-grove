/- Lean-first (no Rocq counterpart).

# An etcd member machine's generation (etcd-dist D6, spec phase, 2026-11-24)

`notes/etcd-dist-d6.md`. Statements only: the definitions a member machine's crash proof is written
in, and the statements of the laws the parallel proof tasks deliver (`abbrev <name>.law : Prop`,
proved by `<name>_law_holds` in the task's own file, as `notes/decisions.md`, "Import tiers: a proof
takes a linked lemma as a law"). Model: kvnet's crashing replica (`KvNet/.../kvnet/TopBoot.lean`:
`kvGen`, `kvGen_boot`, `kvGen_crash`, `kvGen_first`; `TopLevelRobustness.lean`: `kvPc`).

* `MemberCl`: the cluster's names a member's generation is stated at (D7's `clusterAllocN` output:
  the server's raft names, the KV names, the request ids' claims' names, the bootstrap peers, contexts
  and log).
* `memberGen C cfg id`: **what a generation of member `id` starts `NewServer(cfg)` from**, at the
  ambient generation (`hG`'s local ghost state): the cluster's persistent facts (D7's `clusterFacts`)
  and either the first start's slice (D7's `memberSlice`, with the WAL area fresh, `wal.bootRes`:
  `NewServer.specG`'s case, `haveWAL` false) or a restart's facts (`memberRestartFacts`, persistent) and
  the image the last crash left (`srvCrashImage`, at the member's raft names with some registry name:
  `NewServer.specC`'s case, `haveWAL` true).
* `memberPc C cfg id L`: the generation `L`'s precondition (`kvPc`'s shape: `memberGen` at `⟨G, L⟩` and
  the empty package state): the `Q` of `crashPre`/`CrashBootWp` for member machines.
* `memberGen_crash.law`: **the crash law** (`kvGen_crash`'s shape): what the server's run keeps for a
  crash (`Keep`, the run's crash invariants: D6.3/D6.4's design), a later credit, the old generation's
  `crashed`, the file extension's crash rest at the crash premise `Q` (which must imply the WAL's `W1`,
  `walInv_crash`'s premise) and the new generation's cells' invariant give the next generation's
  `memberGen`.
* (retired 2026-11-25, T7) `raftTorn`/`readyCrashTorn.law`, raft's torn-batch law: the WAL fork's
  torn-`Save` fix (`notes/etcd-dist-d6.md` §10, Q1 (a); pin `e94f33b50`) makes a `Save` a crash interrupts
  read back as no `Save`, so raft's `nodeCrash`/`readyCrashEnter` cover every crash (T2's `rnDurK_crash`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftS
public import GooseLang.Ext.Fs.CrashTok
public import GooseLang.Ext.IdIssue.Crash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The cluster's names a member's generation is stated at** (D7's `clusterAllocN`): the server's
raft names `γ` (the cluster's; each member's registry name is its own, `memberGOk`), the KV names
`γk`, the request ids' claims' names, the bootstrap peers `ps` (in `bootstrap`'s order), their
contexts and the bootstrap log `bl`. -/
structure MemberCl [GooseExts] where
  γ : SrvRaft
  γk : KVNames
  issued : GName
  cnt : GName
  wn : GName
  fs : GName
  gen : GName
  ps : List w64
  ctxs : List (List w8)
  bl : List EntryM

/-- `kvCongr` is transitive. -/
theorem kvCongr_trans {a b c : KVNames} (h : kvCongr a b) (h' : kvCongr b c) : kvCongr a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hw, h12, hd, hl, hr, hc, ht, ha⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, gw, g12, gd, gl, gr, gc, gt, ga⟩ := h'
  exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7,
    h8.trans g8, h9.trans g9, h10.trans g10, hw.trans gw, h12.trans g12, hd.trans gd, hl.trans gl,
    hr.trans gr, hc.trans gc, ht.trans gt, ha.trans ga⟩

/-- **Request names the cluster's KV names `γk` cover** (P3-2; B4 S8, 2026-12-04: with the prefixes' map): their KV
names `kvCongr` to `γk` and their ids' prefixes' map `γk`'s (`memberRestart`'s writer, the keep slot's key
`memberKrOk`; the generation slot's `idPfxInv` is at the cluster's map). -/
abbrev memberNmOk [GooseExts] (γk : KVNames) (ρ : ReqNames) : Prop :=
  kvCongr ρ.rd.kv γk ∧ ρ.ids.gen = γk.ids.gen

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A member's first generation, before `NewServer`** (D6.1): its slice of the cluster's allocation
(`memberSlice`: its prefix's first key, its node's boot token, durable state `RaftState.init` and
vacancy, its snapshot directory's map, its wait slot, its store's fresh names), at some store index
names, its prefix's first key at the store's log name (`x = γs.slog`, `memberBoot_of_slice`'s `Hx`; P3-2), and
its WAL area fresh (`wal.bootRes cfg`, from the file extension's start resources: the
`WalAreasInit` start; B4 S10: settled, `wal.bootRes0`, its data directory's claim with nothing logged). `memberBoot_of_slice` turns the slice into `NewServer.specG`'s rows. -/
def memberFirst (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    IProp GF :=
  iprop(∃ (x : GName) (γs : srvApi.KVSNames) (cok rev reg : GName), ⌜x = γs.slog⌝ ∗
    etcdstart.memberSlice C.γ C.ps C.ctxs C.bl C.cnt C.wn C.fs C.gen x γs cok rev reg id ∗
    wal.bootRes0 cfg)

/-- **A member's first start after crashes of earlier first starts** (B4 S3, `notes/etcd-crash-b4.md` §3.1): as
`memberFirst`, but at any incarnation key `(pfx, n)` of its prefix (`memberSliceK`: a crash before `NewServer`'s
first `Save` spends the key's entry and wait token, and the next generation takes a fresh key,
`idIncarnation_alloc`), its prefix's names or their invariant (`idPfxInv`, which the crashed generation allocated),
and the member's areas with a first start's leftovers (`wal.bootResLeftD`; B4 S10: settled, `wal.bootResLeftD0`, so
that the keep slot's allocation can put the data directory's claims in a crash-stable shape: the WAL area fresh or holding `Create`'s
blank WAL, the data directory holding what a crash inside an earlier first start left). `memberFirst` is its
instance at the first key, the prefix's token and fresh areas (`memberFirst_L`). -/
def memberFirstL (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    IProp GF :=
  iprop(∃ (n : Nat) (x : GName) (γs : srvApi.KVSNames) (cok rev reg : GName), ⌜x = γs.slog⌝ ∗
    etcdstart.memberSliceK C.γ C.ps C.ctxs C.bl C.cnt C.wn C.fs C.gen n x γs cok rev reg id ∗
    wal.bootResLeftD0 cfg)

/-- A first start is a first start over leftovers (at the first key, with no leftover). -/
theorem memberFirst_L (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberFirst (GF := GF) C cfg id ⊢ memberFirstL C cfg id := by
  unfold memberFirst memberFirstL
  iintro ⟨%x, %γs, %cok, %rev, %reg, %Hx, Hsl, Hwal⟩
  iexists 0, x, γs, cok, rev, reg
  isplitr
  · ipureintro; exact Hx
  isplitl [Hsl]
  · iapply etcdstart.memberSlice_K $$ Hsl
  iapply wal.bootRes0_bootResLeftD0 $$ Hwal

/-- **A member's later generation, before `NewServer`** (D6.1): the restart's persistent facts at the
request names `ρo` of the incarnation that wrote the files (`memberRestartFacts`: the server's raft
log invariant, the claims, the prefix's generators' facts `idPfxInv`, the mint, the read contexts, the
KV invariant, a registered key of the prefix), and the image the last crash left in the data directory
`dd` (`srvCrashImage`), both at the member's raft names `γ'` (the cluster's with some registry name:
open question Q4 of the note), and the writer's KV names `kvCongr` to the cluster's (P3-2: the restarted names'
`kvCongr`, through `restartNames`), its prefixes' map the cluster's (`memberNmOk`, B4 S8). `memberRestartFacts_alloc` (with `idIncarnation_alloc`) gives the new
incarnation's names; `NewServer.specC` takes the rest. -/
def memberRestart (C : MemberCl) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (ρo : ReqNames) (γ' : SrvRaft), ⌜(∃ r : GName, γ' = { C.γ with reg := r }) ∧ memberNmOk C.γk ρo⌝ ∗
    etcdstart.memberRestartFacts γ' ρo id ∗ srvCrashImage γ' ρo id dd)

/-- **What a generation of member `id` starts `NewServer(cfg)` from** (D6.1; see the file header):
the cluster's persistent facts, and the first start's slice (B4 S3: over a first start's leftovers, `memberFirstL`)
or a restart's image. The files decide
which (`bootstrap`'s `haveWAL`): a WAL in the member's WAL directory is a restart. -/
def memberGen (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    IProp GF :=
  iprop(etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
    (memberFirstL C cfg id ∨ memberRestart C id cfg.DataDir'))

end gen

section pc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The generation `L` at the statement's Go context `lctx` (`L` itself when its context is `lctx`,
which `CrashBootWp` assumes of every generation it quantifies over): so that the program's instances
over `lctx` (`go.Semantics`, the packages' `Assumptions`) apply to `memberGen` at the generation. -/
abbrev atCtx (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-- **Member `id`'s generation `L`, before its boot** (`kvPc`'s shape): `memberGen` at the generation
(at the statement's Go context, `atCtx`) and its empty package state. The precondition a member
machine's `CrashBootWp` is stated at (D4c's generalized bridge). -/
def memberPc (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iprop(memberGen C cfg id ∗ ownGoState ∅)

end pc

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- **The member's crash law** (D6.3/D6.4's deliverable; `kvGen_crash`'s shape): for generations `L`
and `L'` whose Go context is the statement's (`CrashBootWp`'s `lctx`), what the run of `L` keeps for
a crash (`Keep L`: the run's crash invariants and their tokens, e.g. the durability invariant's, the
WAL area's `walInv` with `walCrashTok`, the backend file's, the snapshot directory's, the
`osSharedInv`), a later credit, `L`'s `crashed`, the file extension's crash rest at the crash premise
`Q`, the issue record's crash rest (T10 B6 (b), 2026-11-26: it cancels the old generation's prefix
ids' invariant, `idPfxInv_crash`) and `L'`'s cells' invariant give `L'`'s `memberGen`. `Q` is the
bridge's (D4c): `walInv_crash` needs `Q st st' → W1 walCodec st st'`. -/
abbrev memberGen_crash.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (Keep : GooseLocalGS GF → IProp GF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ Keep L -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      memberGen (hG := ⟨G, atCtx L'⟩) C cfg id)

end crash

end etcd_dist
end EtcdGrove
end Perennial
