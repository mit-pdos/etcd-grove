/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3/M4; branch `robust-scaffold/2026-12-09`, not for landing).** `I_comp`'s laws
(`CompRealize.lean`'s realization), after `RestartComp.lean`: (2) boot's and (4) newServer's `.image w` arms are its
`I_comp_boot_image_X`/`I_comp_newServer_image_X` at `compRP` (P-C1: the keep's and code's WAL store over `walRepR`), so
`I_comp_laws` takes `RestartComp.lean`'s four named restart laws; (1), (2)/(4)'s `.fresh` arms, (3) and (5) are `sorry`
(owners in `SCAFFOLD.md`, "I_comp").

Defs tier: definitions and laws (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR MemberDur DiskImage WalAbs DataAbs DataN DataG dataIdle dataCarry dataFresh
  dataBorn dataBornCertsAt)

/-! ## `I_comp`'s laws (the `sorry`s' owners in `SCAFFOLD.md`, "I_comp") -/

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- `I_comp` at member `i` of a deployment, at the start's names and bootstrap log. -/
abbrev I_compD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI etcdDistGF :=
  I_comp (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P

/-- **The restart's parameters at `I_comp`'s WAL representation** (P-C1): `RestartComp.lean`'s `RestartP` with the WAL
store's restart representation `walRepR` at the generation's heap; the clients' sides `Wc`, `Dc` stay M4-A's and M4-B's
(opaque). At it `compKeepX`/`compCodeX` are `compKeep`/`compCode` (`rfl`). -/
abbrev compRP (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF) : RestartP where
  Rw L a γk γhw := walRepR (hG := ⟨G, atCtx L⟩) a γk γhw
  Wc := Wc
  Dc := Dc

/-- **The data rows ride the data store's client payload** (decision (d), coordinator-approved 2026-12-09): the
payload on a backend's data gives, persistently, the image's data rows `compRestD` at that data, at some registry. A
named law on the parameter `P`: discharging it is the running server's obligation (it keeps `KBc`'s image facts true
at each backend commit; today `srvKBF` in `srvKeepInv`), owned by whoever instantiates `CompP.cl` (M5). `I_comp_crash`
uses it at `KBc D D`, which `dataCarry` keeps across the crash (D1). -/
abbrev compKBRows.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (Dl Dc : backend.Data),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    P.cl.KBc Dl Dc ⊢ □ (∃ γm : GName, compRestD C id γm Dc)

/-- **The run's keep slot across a crash** (I_comp_crash (g), lead-approved 2026-12-09): the slot `P.srvK` at its name
`γs`, its token and the generation's `crashed` give what the crash law needs of the run: raft's durability with the
WAL area's keep (`srvDurKeep`, `srvWalKeep`: `newRaftNode` ran; the born case goes through `rnDurK_crash.law`), or raft's
state before `newRaftNode` with its arm's crash token (an image's boot, the state not yet moved into raft's invariant:
`nodeCrash`), or the arm's crash token alone (a member not born whose raft never started: raft's initial state is in
the member invariant's not-born arm, `compX.unborn`). A named law on the parameter `P`: discharged by whoever
instantiates the custody `P.dirC` and the slot (proving-2's `CompRN`/`compK`, M5/F-C1: it stays a hypothesis of
`I_comp_laws` until `specCaseComp (compK)` is proved). -/
abbrev compSrvCrash.law (C : MemberCl) (id : w64) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (γs : GName),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ P.srvK L N γs -∗ token (GF := etcdDistGF) γs -∗ crashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      (∃ (γn : SrvRaft) (νk : WalNamesK etcdDistGF) (h : WalH etcdDistGF), ⌜γn.cl = C.γ.cl ∧ P.walA L h.toWalA⌝ ∗
          srvDurKeep γn id νk h ∗ srvWalKeep h) ∨
        (∃ (S : RaftState) (x : CrashNames), raftState C.γ.cl id S ∗ nodeCrashTok C.γ.cl id x) ∨
        (∃ x : CrashNames, nodeCrashTok C.γ.cl id x))

/-- **The data side of a birth by the crash** (PLACEHOLDER, lead-approved as a hypothesis 2026-12-09; n2os's to
discharge, its final form from n2os's D1b): a pending birth (`phaseOk (.pending md) b`: the first `Save` written, none
synced) that the crash turns into a birth (the WAL keeps the `Save`). Go reaches it: the first `Save` written, not
synced, a crash, a restart that reads WAL and backend as an image. The data store crashed fresh (`dataIdle … false`,
`dataCarry … false`) at the backend `D`; with the member's half of the data lifecycle and the born state's
certificates, it becomes the born data at rest (`dataIdle … true`, `dataCarry … true`, `dataBorn`), so `compDiskI`
stays as it is. Not provable as stated (n2os, 2026-12-09): the fresh carry has no payload `KBc` (D1b adds it), and a
durably empty backend (bbolt's init, `D = ∅`) is reachable after the first `Save` (the meta bucket's commit is batched),
which the born rows refute; n2os is settling it (a `placed` stage of `DbFresh`, option (A)). -/
abbrev dataBirthCrash.law (P : CompP etcdDistGF) : Prop :=
  ∀ (L' : GooseLocalGS etcdDistGF) (c : DataN) (d' : DataAbs) (D : backend.Data),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L'⟩;
    (⊢ dataIdle L' c P.cl false d' -∗ dataCarry L' c P.cl false d' -∗ dataFresh c.γf (1 : Qp).half (.stage D) -∗
      (∃ j : w64, dataBornCertsAt c.γd c.γix j) -∗ ⌜d'.db = some D⌝ ={⊤ \ ↑memberRobustN}=∗
      dataIdle L' c P.cl true d' ∗ dataCarry L' c P.cl true d' ∗ dataBorn c.γf)

/-- **The crash's later credits** (PLACEHOLDER, FALSE AS STATED: credits are not created; no theorem proves it, and
`I_comp_laws` passes `sorry` for it). The member's crash spends `1 + k` credits (`dataBody_crash`'s three, opening
`memberInvR`, `rnDurK_crash.law`'s one) where the facade's crash law gives `£ 1`. It stands for F10 (coordinator-approved
2026-12-09): the facade's `crash.law` pre at `£ (1 + k)`, deposited by theorem A′'s proof in the generation slot's
booted arm from the deployment literal's pure steps; once F10 lands, this hypothesis is replaced by the law's own
credits. -/
abbrev compCrashCredits.law (k : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ (£ 1 : IProp etcdDistGF) ={⊤}=∗ (£ (1 + k) : IProp etcdDistGF))

/-- **(1) first** (`sorry`): the start's share and the machine's file start give the components at rest at
`.fresh` (no WAL, no data directory: `walRepC`'s `none`, `dataIdleFresh`'s `member`-less arm), the lifecycles
allocated at `(.none, .absent)`, the first start's non-area rows and `slotProto .fresh`. -/
theorem I_comp_first (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.first.law (I_compD c d boot i P) c d boot i := by
  sorry

/-- (2) boot's `.fresh` arm (`sorry`): allocate the stores over the rest (the WAL store at `walRepC`'s fresh arms
opened, `isDataStore` at `first`), `memberInvR` at the not-born arm, raft's arm; the code's custody. -/
theorem I_comp_boot_fresh (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L .fresh -∗ (I_comp C cfg id P).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L .fresh ∗ (I_comp C cfg id P).keep γm L) := by
  sorry

/-- (2) boot's `.image w` arm: `RestartComp.lean`'s `I_comp_boot_image_X` at `compRP`, over its three restart laws
(M4-A's WAL store allocation, M4-B's data store's, the member's boot at an image). -/
theorem I_comp_boot_image (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) C cfg id P) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L (.image w) -∗ (I_comp C cfg id P).proto γm L (.image w) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L (.image w) ∗
        (I_comp C cfg id P).keep γm L) :=
  I_comp_boot_image_X (compRP Wc Dc) C cfg id P hW hD hM w L γm

/-- **(2) boot**, by the abstract state's case (the two arms above). -/
theorem I_comp_boot (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P) :
    MemberDiskI.boot.law (I_compD c d boot i P) (memberClD c d boot) (memberIdD d i) := by
  intro L γm ds
  cases ds with
  | fresh => exact I_comp_boot_fresh _ _ _ P L γm
  | image w => exact I_comp_boot_image Wc Dc _ _ _ P hW hD hM w L γm

/-- **(3) crash** (`sorry`): the stores' crash laws (`walRep_crash`, `dataBody_crash`) under the keep's tokens, the
member invariant's crash (its not-born arm's halves, or the birth's persistent exports), raft's (the run's keep slot,
`compSrvCrash.law`: `rnDurK_crash.law` with `WalBornCrash` for a born member, `nodeCrash` otherwise), at the abstract
state the components' outcomes give (`absOf`). Over the named laws `compSrvCrash.law`, `compKBRows.law` (the data rows of
an image), `rnDurK_crash.law`, `dataBirthCrash.law` (a birth by the crash) and `compCrashCredits.law 4` (F10's
placeholder). -/
theorem I_comp_crash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i) P)
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i) P)
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hDB : dataBirthCrash.law P) (hcr : compCrashCredits.law 4) :
    MemberDiskI.crash.law (I_compD c d boot i P) etcdCQ := by
  sorry

/-- **(5) restCrash** (`sorry`): the components at rest cross a crash (`walRepC`, `dataIdle`'s rows; the one credit
strips the later). -/
theorem I_comp_restCrash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.restCrash.law (I_compD c d boot i P) (memberClD c d boot) etcdCQ := by
  sorry

/-- (4) newServer's `.fresh` arm (`sorry`; `NewServer`'s first-start arm at the component custody). -/
theorem I_comp_newServer_fresh (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L .fresh -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) := by
  sorry

/-- (4) newServer's `.image w` arm: `RestartComp.lean`'s `I_comp_newServer_image_X` at `compRP`, over
`newServerR.law` (`NewServer`'s crashed arm at the component custody). -/
theorem I_comp_newServer_image (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (hNS : newServerR.law (compRP Wc Dc) c d boot i P) (w : DiskImage)
    (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) :=
  I_comp_newServer_image_X (compRP Wc Dc) c d boot i P hNS w L γm cv lg hL hT

/-- **(4) newServer**, by the abstract state's case (the two arms above). -/
theorem I_comp_newServer (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hNS : newServerR.law (compRP Wc Dc) c d boot i P) :
    MemberDiskI.newServer.law (I_compD c d boot i P) c d boot i := by
  intro L γm ds cv lg hL hT
  cases ds with
  | fresh => exact I_comp_newServer_fresh c d boot i P L γm cv lg hL hT
  | image w => exact I_comp_newServer_image Wc Dc c d boot i P hNS w L γm cv lg hL hT

/-- **`I_comp`'s laws** (from the lemmas above: the `sorry`'d ones, and the `.image` arms over `RestartComp.lean`'s
named restart laws at `compRP Wc Dc`). -/
theorem I_comp_laws (Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF)
    (hW : walBootR.law (compRP Wc Dc)) (hD : dataBootR.law (compRP Wc Dc) P)
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P)
    (hNS : newServerR.law (compRP Wc Dc) c d boot i P)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i) P)
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i) P)
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hDB : dataBirthCrash.law P) :
    MemberDiskI.Laws (I_compD c d boot i P) c d boot i where
  first := I_comp_first c d boot i P
  boot := I_comp_boot Wc Dc c d boot i P hW hD hM
  -- `compCrashCredits.law 4` is false as stated (F10's placeholder, `CompLaws.lean`): the one `sorry` passed for it,
  -- until F10's facade change gives the crash law its credits
  crash := I_comp_crash c d boot i P hS hKB hR hDB sorry
  restCrash := I_comp_restCrash c d boot i P
  newServer := I_comp_newServer Wc Dc c d boot i P hNS

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
