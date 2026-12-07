/- Lean-first (no Rocq counterpart).

# `bootstrap`'s first-start crash-mode contract on a member machine: the open law `bootstrap.firstK.law` (hNS H3)

(hNS H3, 2026-12-07; ledger "hNS H3"; coordinator-E #84 7469560227 Q1.) A member whose data directory a generation's
keep slot holds boots under `bootstrapContractK` (`FirstContractK.lean`), not `bootstrapContract`, which
`bootstrap.wp_proof_dist` gives (`BootDist.lean`): nothing turns a plain-mode contract into one that moves the slot. Until
H7 proves it from `bootstrap`'s cores (with #85's `isMemberBootstrapped` over the network), it is an **open law** of
theorem A (`etcdBootCOff_holds`'s hypothesis `hBK`, tracked in `notes/STATUS.md`'s open-law list), never an axiom, and
no top-level statement takes it:
* `bootstrap.firstK.law`: at `bootstrap.specDist`'s shape (its binders and premises), given the package's
  initialization and the round tripper's contract `bootRTOk`, `bootstrapContractK` (frame `emp`) at every keep slot;
* `bootPremiseDistK`, `bootPremiseDistK_of_firstK`: `bootPremiseDist`/`bootPremiseDist_of_specDist` over it, the form
  the member's boot (`MemberCrashBoot.lean`) uses.

A defs module: it takes the law as a hypothesis and imports no proof.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootDist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- (hNS H3) **`bootstrap`'s first-start crash-mode contract at `etcd_safe`'s shape** (the file header): at
`bootstrap.specDist`'s binders and premises, from the package's initialization and the round tripper's contract,
`bootstrapContractK` at every keep slot (its extension instances `X`, generation `L`, phase and token names, key and
keeps). Open until H7; no axiom. -/
abbrev bootstrap.firstK.law [π : Net.NetProtoGS] : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF),
  -- `bootstrap.specDist`'s shape
  (∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).length = 1) → GMap.size U.initMap ≤ etcd_dist.typed.maxMembers →
  U.peer = U.initURLs cfg.Name' → U.client.length = 1 →
  -- `bootstrap.specDist`'s premises (but `cfg.UnsafeNoFsync' = false`, which the contract's `bootCfgOk` gives)
  bootGo.idRaftOk cfg U → bootGo.urlsNe U →
  bootGo.bootURLsPlain U →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) →
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    etcd_dist.bootRTOk (hG := hG) γ (bootGo.id cfg U) (bootGo.dir U cfg.InitialClusterToken') -∗
    bootstrapContractK (GF := GF) iprop(emp) cfg U γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
      (bootGo.dir U cfg.InitialClusterToken') X L γph γt kr KbL KbcL

end law

namespace etcd_dist

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [π : NetProtoGS]

/-- (hNS H3) **`bootPremiseDist` at the keep slot**: `bootstrapContractK` (frame `emp`) at the slot's parameters in
place of `bootstrapContract`. -/
def bootPremiseDistK (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) : IProp GF :=
  iprop(□ ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft),
      ⌜cfgOk token name cfg ∧ Uok U ∧
        γ.vs = ps ∧ γ.rule = srvRule (W64 0) bootLog ∧ γ.boot = bootLog⌝ -∗
      bootRTOk (hG := hG) γ id dir -∗
      letI : MemStorReg GF := ⟨γ.reg⟩
      bootstrapContractK iprop(emp) cfg U γ id ctxs N dir X L γph γt kr KbL KbcL)

instance bootPremiseDistK_persistent (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString)
    (Uok : BootURLs → Prop) (id : w64) (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName)
    (kr : SrvKeepKey GF) (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) :
    Persistent (bootPremiseDistK (GF := GF) N ps bootLog ctxs dir token name Uok id X L γph γt kr KbL KbcL) := by
  unfold bootPremiseDistK; infer_instance

/-- (hNS H3) **`bootPremiseDistK` from the open law `bootstrap.firstK.law`** (as `bootPremiseDist_of_specDist`). -/
theorem bootPremiseDistK_of_firstK [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hb : ∀ [MemStorReg GF], _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := GF) (hG := hG))
    (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF)
    (hfips : crypto.fips140.GodebugFips140Off)
    (hidr : id ≠ W64 18446744073709551615 ∧ id ≠ W64 18446744073709551614)
    (hfacts : ∀ U, Uok U → bootGoAt ps ctxs dir token name id U)
    (hlog : ∃ bl : List LogEntry, BootLog ps ctxs bl ∧ bootLog = LogEntry.toEntries bl 0) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootPremiseDistK (GF := GF) N ps bootLog ctxs dir token name Uok id X L γph γt kr KbL KbcL := by
  iintro #Hpkg
  iunfold bootPremiseDistK
  imodintro
  iintro %cfg %U %γ %Hp #Hrt
  obtain ⟨hc, hu, hvs, -, hboot⟩ := Hp
  obtain ⟨hplain, hps, hctxs, hdir, hid, hnp, hune, hiok, h1, h64, hpeer, hcl⟩ := hfacts U hu
  obtain ⟨bl, hbl, hbl0⟩ := hlog
  obtain ⟨hname, -, htok, -⟩ := hc
  have hid' : bootGo.id cfg U = id := by unfold bootGo.id; rw [htok, hname]; exact hid
  rw [← hname] at hpeer
  subst hps hctxs hdir hid' hboot htok
  have hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' := by
    rw [hbl0]; exact memBoot_bootLog U _ bl hplain hnp hbl
  iapply (letI : MemStorReg GF := ⟨γ.reg⟩
    hb cfg U γ N X L γph γt kr KbL KbcL h1 h64 hpeer hcl
      (by unfold bootGo.idRaftOk; exact hidr) hune hplain hfips hiok hvs ⟨bl, hbl, hbl0⟩ hmem)
  all_goals first | iexact Hpkg | iexact Hrt

end defs

end etcd_dist
end EtcdGrove
end Perennial

end
