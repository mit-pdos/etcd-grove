/- Lean-first (no Rocq counterpart).

**`compCrashCreated.law`, stated and proved** (E #84 7583522533; S0 R9 arm (iii′)): a not-born member's crash after
`Create`, before `newRaftNode`, is a first start's crash whose WAL is the store's open arm at `Create`'s shot.

* `compArmCreated`, `compWalA_crash.law`, `compCrashCreated.law`: arm (iii′)'s WAL side (narrowed to `Create`'s history
  `walHistH h [] true`), the WAL area's crash law (a premise of the law) and the law, moved here verbatim from
  `CompLaws.lean` so that `I_comp_crash` (which imports this module) uses the proof instead of taking the law.
* `compCrashCreated_holds` (F12 lead's proof): the WAL row and its crash by `compCreated_row`/`compCreatedRow_crash`
  (F12 (A), `CompCrashUnborn.lean`), the data and protocol half by `compCrash_unbornTail`.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberWalBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRestCrash
public import Proof.go_etcd_io.raft.v3.RaftStateExcl
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR WalAbs WalFresh DbFresh DataAbs DataPh dataFresh)

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (S0 R9, finding 9, coordinator-E #84 7581368028; narrowed #84 7583522533) **Arm (iii′)'s WAL side**: `Create`
returned (its shot, the handle `h` with its keep), raft not started: the created WAL at `Create`'s history `[]`, which
the slot holds exclusively (`walHistH h [] true`) from the shot until `newRaftNode`. Go writes nothing to the WAL
before raft's first `Save` (`raft.go:276`), so nothing moves the history in that window. The earlier form (a history
`Hs` synced to `m0`, every prefix from `m0` on reading as the empty history, `walReadFrom m0 Hs (walRead [])`) admitted
a blank `Save` Go never writes. -/
def compArmCreated [HeapGS .hasLC etcdDistGF] (n : CompRN etcdDistGF) (h : WalH etcdDistGF) : IProp etcdDistGF :=
  iprop(⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ srvWalKeep h ∗ walHistH h [] true)

/-- **The member's WAL area at the next generation** (gap 3, coordinator-approved 2026-12-09, a law on `P`): the area
`a` of generation `L` at the new WAL names `W'` a crash builds on the same roots (`memberWal_crash`'s and
`walRepR_closed_crash`'s `W'.roots = a.R`) is the member's area at the next generation `L'` (`compDiskF`/`compDiskI`'s
`P.walA L' a'`). Owned by whoever instantiates `CompP` (M5, beside `compKBRows.law`). -/
abbrev compWalA_crash.law (P : CompP etcdDistGF) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF) (W' : WalFs.WalGS etcdDistGF),
    P.walA L a → W'.roots = a.R → P.walA L' { a with W := W' }

/-- (S0 R9, finding 9, coordinator-E #84 7581368028; its WAL side is F12's) **A not-born member's crash after `Create`,
before `newRaftNode`** (the slot's arm (iii′)): the WAL store's representation (its open arm, at the handle `h` the
slot's `compArmCreated` names), the member invariant's not-born halves (as `compCrash_unbornF` takes them, the
not-born mark whole: the store's half and the slot's), the data body and the arm's crash token give the next
generation's first-start disk and protocol state. A created WAL whose synced prefixes read as the empty history crashes
to an unsaved WAL (or none), so the member restarts `.fresh`. A named law on `P` (its discharge: the WAL's crash of the
open, unsaved arm, F12's, then `compCrash_unbornF`'s data and protocol halves). Its pure premises
`compWalA_crash.law P` and `receiptBound etcdDistGF ≤ 2 ^ 62` are the T6 premises (coordinator-E #84 7583160309);
(hKBnone (C′), E #84 7590316133) no `.none` witness: the created WAL is unsaved (`compCreated_row`). -/
abbrev compCrashCreated.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (N : CompN) (n : CompRN etcdDistGF) (h : WalH etcdDistGF)
    (w : WalAbs) (k : Perennial.EtcdGrove.Robust.WalFresh) (b : Perennial.EtcdGrove.Robust.DbFresh) (s : Bool) (d : DataAbs) (ph : Perennial.EtcdGrove.Robust.DataPh)
    (x : CrashNames),
    N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn →
    w.fresh? = some k → (∀ md, k ≠ .pending md) → Perennial.EtcdGrove.Robust.phaseOk P.cl.C k b →
    compWalA_crash.law P → receiptBound etcdDistGF ≤ 2 ^ 62 →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberCrash.memberClusterFacts C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 3 -∗
      walRepR n.a n.γk n.γhw n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s k b -∗
      Perennial.EtcdGrove.Robust.walUnbornG n.γbn -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.at N.γkb) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.at N.γkb) n.g -∗
      (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) -∗
      compArmCreated n h -∗
      -- (finding 9 (a), E #84 7584437000) arm (iii′)'s receipt, whole and unlent: `unborn` holds `raftState init`
      -- (`compX_unborn_unlent`)
      ghostVar n.γrl (1 : Qp) false ={⊤}=∗
      ∃ γm' : GName, compDiskF C cfg id P L' ∗ compProtoF (hG := ⟨G, atCtx L'⟩) C id γm')

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
