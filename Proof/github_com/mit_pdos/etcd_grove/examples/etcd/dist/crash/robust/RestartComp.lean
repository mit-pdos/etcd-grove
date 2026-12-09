/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-C; branch `robust-m4-laws/2026-12-09`, not for landing).** `I_comp`'s (`CompRealize.lean`)
`.image w` arms of (2) `boot` and (4) `newServer`, over the components, with the WAL store at a restart in M4-A's
form.

**The WAL keep at a restart (P-C1, a proposal for `CompRealize.lean`, proving-3's).** `compKeep`/`compCode` name the
WAL store as `walStore walStoreN γwa (walRep h) tok` at an open handle `h`; a restart's boot has no handle (the WAL is
opened later, inside `NewServer`, `walHandleStepK`). M4-A's restart store is `walStore walStoreN γw (walRepR a γk γhw)
tok`, `walRepR` the closed arm or `∃ h, walHdlS γhw h ∗ ⌜h.toWalA = a⌝ ∗ walRep h w`. So here `compKeepX`/`compCodeX`
are `compKeep`/`compCode` with the handle binder `h` replaced by the area `a` and the store's names `γk γhw`, the rep by
`RP.Rw a γk γhw` (`walRepR` once M4-A lands), and `P.walA L h.toWalA` by `P.walA L a`. Nothing else changes.

The hypotheses (`RestartComp.lean`'s laws, at `I_comp`'s names):
- `walBootR.law` (M4-A): the WAL's closed form `walRepC a w` at the image allocates the restart store.
- `dataBootR.law` (M4-B): `dataIdle … true d ∗ dataCarry … true d` allocate the data store.
- `memBootR.law` (member level): the image rows `compRestI`, `compProto (.image w)`, the birth's exports, the stores'
  client sides and (2)'s premises give the member invariant at its born arm, raft's crash token and `code`'s rows.
- `newServerR.law`: `NewServer`'s step at the component custody (`hNSC`'s remainder, F-C1).
Proved here: `I_comp_boot_image_X`, `I_comp_newServer_image_X`, over those (no `sorry`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur DiskImage WalAbs DataAbs absOf DataN DataCl DataG walRepC walStore
  walStoreN walSaved dataBorn dataIdle dataCarry isDataStore)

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

/-- **The restart's parameters of the WAL and data stores** (M4-A's and M4-B's, opaque here): the WAL store's restart
representation at the area `a` and its names `γk γhw` (`walRepR`), the WAL client's side after the allocation
(`ghostVar γwa ½ w` and the pins: what the custody `P.dirC` takes), and the data client's (the closed backend's side at
`run false`). -/
structure RestartP where
  Rw : WalA etcdDistGF → GName → GName → WalAbs → IProp etcdDistGF
  Wc : WalA etcdDistGF → GName → GName → GName → WalAbs → IProp etcdDistGF
  Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF

/-- **The keep, the WAL store at a restart's form** (P-C1: `compKeep` with `h` ↦ `a γk γhw`, `walRep h` ↦ `RP.Rw a γk γhw`). -/
def compKeepX (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗
    ∃ (N : CompN) (g : DataG) (a : WalA etcdDistGF) (γk γhw γwa γt γtw γtm : GName) (x : CrashNames),
      ⌜N.c.dd = cfg.DataDir' ∧ P.walA L a⌝ ∗
      isDataStore N.c P.cl g γt ∗ token (GF := etcdDistGF) γt ∗
      walStore (L := atCtx L) walStoreN γwa (RP.Rw a γk γhw) (token (GF := etcdDistGF) γtw) ∗
        token (GF := etcdDistGF) γtw ∗
      memberInvR (compX C id N.c) P.cl.C N.γwf N.c.γf γtm ∗ token (GF := etcdDistGF) γtm ∗
      nodeCrashTok C.γ.cl id x)

/-- **The code, the WAL store at a restart's form** (P-C1, as `compKeepX`). -/
def compCodeX (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) (ds : MemberDur) : IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (g : DataG) (a : WalA etcdDistGF) (γk γhw γwa γt γtw r : GName) (dsd : DirState)
      (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF),
    ⌜N.c.dd = cfg.DataDir' ∧ compDirOf C.ctxs ds dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
      ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
    isDataStore N.c P.cl g γt ∗ walStore (L := atCtx L) walStoreN γwa (RP.Rw a γk γhw) (token (GF := etcdDistGF) γtw) ∗
    P.dirC L N ρ dsd ∗
    srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **(M4-A) The WAL store's allocation at a restart**: the closed form at a saved WAL (`absOf`'s image), a credit and
`notCrashed` give the restart store (its invariant and crash token) and the client's side. -/
abbrev walBootR.law (RP : RestartP) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF) (w : WalAbs),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ walRepC a w -∗ £ 1 -∗ notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ∃ (γk γhw γwa γtw : GName),
        walStore (L := atCtx L) walStoreN γwa (RP.Rw a γk γhw) (token (GF := etcdDistGF) γtw) ∗
        token (GF := etcdDistGF) γtw ∗ RP.Wc a γk γhw γwa w)

/-- **(M4-B) The data store's allocation at a restart**: the data at rest for a born member and its carry, a credit
and `notCrashed` give `isDataStore` with its token and the client's side. -/
abbrev dataBootR.law (RP : RestartP) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (c : DataN) (d : DataAbs),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ dataIdle L c P.cl true d -∗ dataCarry L c P.cl true d -∗ £ 1 -∗ notCrashed (hC := L.goose_crashGS)
      ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ∃ (g : DataG) (γt : GName),
        isDataStore c P.cl g γt ∗ token (GF := etcdDistGF) γt ∗ RP.Dc c g γt d)

/-- **(member level) The member's boot at an image** (`slot_boot`'s `.image` arm without the keep slot, plus the
member invariant at its born arm): (2)'s premises, the image rows, the protocol state, the birth's exports, the stores'
client sides and two credits give the member invariant with its token, raft's crash token and `code`'s rows. -/
abbrev memBootR.law (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ws : DiskImage) (N : CompN) (a : WalA etcdDistGF) (w : WalAbs)
    (d : DataAbs) (md : List w8) (g : DataG) (γk γhw γwa γt : GName),
    N.c.dd = cfg.DataDir' → absOf ws.S w d = .image ws →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      compRestI C id γm ws.σ ws.D ws.S -∗ compProto C id γm (.image ws) -∗
      walSaved N.γwf md -∗ dataBorn N.c.γf -∗ RP.Wc a γk γhw γwa w -∗ RP.Dc N.c g γt d -∗ £ 2
      ={⊤ \ ↑memberRobustN}=∗
      ∃ (r γtm : GName) (x : CrashNames) (dsd : DirState) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF),
        ⌜compDirOf C.ctxs (.image ws) dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
          ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
        memberInvR (compX C id N.c) P.cl.C N.γwf N.c.γf γtm ∗ token (GF := etcdDistGF) γtm ∗
        nodeCrashTok C.γ.cl id x ∗
        P.dirC L N ρ dsd ∗ srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **(2) boot's `.image w` arm** (`I_comp_boot_image`'s statement at `compKeepX`/`compCodeX`), over the three laws. -/
theorem I_comp_boot_image_X (RP : RestartP) (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (P : CompP etcdDistGF) (hW : walBootR.law RP) (hD : dataBootR.law RP P)
    (hM : memBootR.law RP C cfg id P) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L (.image w) -∗ (I_comp C cfg id P).proto γm L (.image w) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ compCodeX RP C cfg id P γm L (.image w) ∗
        compKeepX RP C cfg id P γm L) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [I_comp, compDisk]
  iintro #Hpp #Hcf #Hnb Hd Hp Hlc4 Hnc
  iunfold compDiskI at Hd
  icases Hd with ⟨%N, %a, %wa, %da, %md, ⟨%hdd, %ha, %habs⟩, Hwr, Hdi, Hdc, #Hws, #Hdb, Hrest⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ Hlc4 with ⟨Hl1, Hl3⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hl3 with ⟨Hl1', Hl2⟩
  imod (hW L a wa) $$ Hwr Hl1 Hnc with ⟨Hnc, %γk, %γhw, %γwa, %γtw, #Hwst, Htw, Hwc⟩
  imod (hD L N.c da) $$ Hdi Hdc Hl1' Hnc with ⟨Hnc, %g, %γt, #Hdst, Htt, Hdcl⟩
  imod (hM L γm w N a wa da md g γk γhw γwa γt hdd habs) $$ Hpp Hcf Hnb Hrest Hp Hws Hdb Hwc Hdcl Hl2
    with ⟨%r, %γtm, %x, %dsd, %ρ, %E₀, %hpure, Hminv, Htm, Hnct, Hdir, #Hsrl, Hids, Hkv⟩
  imodintro
  iframe Hnc
  isplitl [Hdir Hids Hkv]
  · iunfold compCodeX
    iexists N, g, a, γk, γhw, γwa, γt, γtw, r, dsd, ρ, E₀
    isplitr
    · ipureintro; exact ⟨hdd, hpure⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitr
    · iExactEq Hwst; rfl
    isplitl [Hdir]
    · iexact Hdir
    isplitr
    · iExactEq Hsrl; rfl
    iframe
  · iunfold compKeepX
    isplitr
    · iunfold memberCrash.memberClusterFacts; iexact Hcf
    iexists N, g, a, γk, γhw, γwa, γt, γtw, γtm, x
    isplitr
    · ipureintro; exact ⟨hdd, ha⟩
    isplitr
    · iExactEq Hdst; rfl
    isplitl [Htt]
    · iexact Htt
    isplitr
    · iExactEq Hwst; rfl
    iframe

/-- **`NewServer`'s step at an image over the components** (`hNSC`'s remainder at the component custody, F-C1; the
`bootstrap` restart branch over M4-A's and M4-B's specs inside it): `newServer.law`'s image case at `compCodeX`. -/
abbrev newServerR.law (RP : RestartP) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      compCodeX RP (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false))

/-- **(4) newServer's `.image w` arm** (`I_comp_newServer_image`'s statement at `compCodeX`), from `newServerR.law`. -/
theorem I_comp_newServer_image_X (RP : RestartP) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (hNS : newServerR.law RP c d boot i P) (w : DiskImage) (L : GooseLocalGS etcdDistGF)
    (γm : GName) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      compCodeX RP (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) :=
  hNS w L γm cv lg hL hT

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
