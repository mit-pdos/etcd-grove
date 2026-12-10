/- Lean-first (no Rocq counterpart).

**F12's discharge of `compCrashCreated.law`** (E #84 7583522533; S0 R9 arm (iii′)): a not-born member's crash after
`Create`, before `newRaftNode`, is a first start's crash whose WAL is the store's open arm at `Create`'s shot.

* `compArmCreatedN`, `compCrashCreated.lawN`: arm (iii′)'s WAL side narrowed to `Create`'s history, `walHistH h [] true`
  (the slot holds it exclusively from the shot until `newRaftNode`; Go writes nothing to the WAL before raft's first
  `Save`, `raft.go:276`), and the law at it. The narrowing is approved (E #84 7583522533) and is the S0 lead's to make in
  `CompLaws.lean`'s `compArmCreated`; until then the law is restated here. Against the current `compArmCreated` (`∃ Hs
  m0, walHistH h Hs true ∗ walSyncedLb m0 ∗ ⌜walOkFrom m0 Hs ∧ walReadFrom m0 Hs (walRead [])⌝`) it does not close: a
  crash may keep a non-empty prefix that only reads as fresh (a blank `Save`), whose row is not an unsaved one.
* `compCrashCreated_holdsN`: the law, proved: the WAL row and its crash by `compCreated_row`/`compCreatedRow_crash`
  (F12 (A), `CompCrashUnborn.lean`), the data and protocol half by `compCrash_unbornTail`.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLaws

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

/-- (F12, E #84 7583522533) **Arm (iii′)'s WAL side, narrowed**: `compArmCreated` with `Create`'s history `[]` in place
of a history synced to `m0` whose prefixes from `m0` read as fresh. -/
def compArmCreatedN [HeapGS .hasLC etcdDistGF] (n : CompRN etcdDistGF) (h : WalH etcdDistGF) : IProp etcdDistGF :=
  iprop(⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗ srvWalKeep h ∗ walHistH h [] true)

/-- **`compCrashCreated.law` at the narrowed arm** (`compArmCreatedN`), otherwise verbatim. -/
abbrev compCrashCreated.lawN (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (N : CompN) (n : CompRN etcdDistGF) (h : WalH etcdDistGF)
    (w : WalAbs) (k : WalFresh) (b : DbFresh) (s : Bool) (d : DataAbs) (ph : DataPh) (x : CrashNames),
    N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn →
    w.fresh? = some k → (∀ md, k ≠ .pending md) → Perennial.EtcdGrove.Robust.phaseOk P.cl.C k b →
    Perennial.EtcdGrove.Robust.gapL_revLost (GF := etcdDistGF) N.c n.g →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberCrash.memberClusterFacts C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 3 -∗
      walRepR n.a n.γk n.γhw n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g).unborn -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ unsavedTie (compX C id N.c n.g) P.cl.C n.γnm n.γhw s k b -∗
      Perennial.EtcdGrove.Robust.walUnbornG n.γbn -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c P.cl n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c P.cl n.g -∗
      (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) -∗
      compArmCreatedN n h ={⊤}=∗
      ∃ γm' : GName, compDiskF C cfg id P L' ∗ slotProtoF (hG := ⟨G, atCtx L'⟩) C id γm')

/-- (F12, E #84 7583522533) **`compCrashCreated.law` (narrowed) holds** at every `P` meeting `compWalA_crash.law` and
the receipt bound: the store at `Create`'s shot is its open arm at `h`, unsaved, with a server's metadata
(`compCreated_row`: the closed and fresh arms, `.none` and the closed form refuted); the history `[]` the slot holds
crashes to an unsaved row (`compCreatedRow_crash`, the `.none` outcome under `False`), inside the data's crash; the
rest is `compCrash_unbornTail` with the slot's `srvWalKeep h` (the unsaved WAL's tie and the backend-removed flag are
not needed: the row is unsaved whatever the backend). -/
theorem compCrashCreated_holdsN (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (hWA : compWalA_crash.law P) (hRB : receiptBound etcdDistGF ≤ 2 ^ 62) :
    compCrashCreated.lawN C cfg id P := by
  intro L L' V' N n h w k b s d ph x hN hk hnp hph hgap
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS
  have hN0 := hN
  obtain ⟨hdd, hwa, hR', hgeo, hγbn, hγpn⟩ := hN0
  iintro #Hcf #Hcr #Hos Hrest Hic Hlc Hwr #Hai Hf1 Hf2 Hdf Hun Hrs Hti Hunb #Hids Hbody #HH Htok Harm
  iunfold compArmCreatedN at Harm
  icases Harm with ⟨%ha, #Hs, Hk, HH0⟩
  rw [← ha] at hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa⟩ := hgeo
  have hpa' : h.dir = srvWalDirOf N.c.dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir :=
    ⟨hpa.1, hia, hpa.2.1, hpa.2.2⟩
  -- the store's open arm at `Create`'s shot: unsaved, a server's metadata
  icases compCreated_row n.a n.γk n.γhw n.γnm n.γds h ha w k hk hnp $$ [Hwr HH0] with ⟨%hc, HH0⟩
  · iframe Hwr Hs HH0
  ihave #Hd0 : iprop(letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) $$ []
  · rw [← ha]
    iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
    icases Hai with ⟨-, -, #Hd⟩
    iexact Hd
  iclear Hrs Hti
  -- the WAL row's crash
  have hW : ∀ W' : WalFs.WalGS etcdDistGF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
        WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
        WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
        Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
        iprop(walHistH h [] true ∗ ⌜∃ id cid : w64, h.md = walMetaEnc id cid⌝ ∗
          WalFs.dirDurable (W := h.W) h.r) ={⊤}=∗
        compRowOutP (hG := ⟨G, atCtx L'⟩) P.cl.C { h.toWalA with W := W' } N.c.dd False := by
    intro W'
    exact compCreatedRow_crash L L' h P.cl.C N.c.dd hpa' hr W'
  iapply compCrash_unbornTail C cfg id P L L' (hWA L L') hRB V' N n h ha k b d ph x hN hnp hph hgap _ False
    (fun e => e.elim) hW
    $$ Hcf Hcr Hos Hrest Hic Hlc Hk [HH0] Hf1 Hf2 Hdf Hun Hunb Hids Hbody HH Htok
  iframe HH0 Hd0
  ipureintro; exact hc.2

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
