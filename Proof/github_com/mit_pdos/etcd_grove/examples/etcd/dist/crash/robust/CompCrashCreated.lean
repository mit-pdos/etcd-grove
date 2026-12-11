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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashUnborn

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

/-- (S0 R9, finding 9, coordinator-E #84 7581368028; narrowed #84 7583522533) **Arm (iii′)'s WAL side**: `Create`
returned (its shot, the handle `h` with its keep), raft not started: the created WAL at `Create`'s history `[]`, which
the slot holds exclusively (`walHistH h [] true`) from the shot until `newRaftNode`. Go writes nothing to the WAL
before raft's first `Save` (`raft.go:276`), so nothing moves the history in that window. The earlier form (a history
`Hs` synced to `m0`, every prefix from `m0` on reading as the empty history, `walReadFrom m0 Hs (walRead [])`) admitted
a blank `Save` Go never writes. -/
def compArmCreated [HeapGS .hasLC etcdDistGF] (n : CompRN etcdDistGF) (h : WalH etcdDistGF) : IProp etcdDistGF :=
  iprop(⌜h.toWalA = n.a⌝ ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h ∗
    -- (4(b), H1, coordinator-E #84 7595595651) the slot's quarter of the second one-shot (unshot at a first start)
    Perennial.EtcdGrove.Robust.walHdlQ n.γhw2 ∗ srvWalKeep h ∗ walHistH h [] true)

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
      walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w -∗ Perennial.EtcdGrove.Robust.walAreaInv n.a -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k -∗
      dataFresh N.c.γf (1 : Qp).half b -∗ (compX C id N.c n.g n.γrl).unborn -∗
      Perennial.EtcdGrove.Robust.walRmB n.γds s -∗ phaseTie (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) n.γnm n.γhw s k b -∗
      Perennial.EtcdGrove.Robust.walUnbornG n.γbn -∗ compIdsK C id N.c.γd n.γbn L -∗
      Perennial.EtcdGrove.Robust.dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph -∗ Perennial.EtcdGrove.Robust.dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g -∗
      (letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS; nodeCrashTok C.γ.cl id x) -∗
      compArmCreated n h -∗
      -- (finding 9 (a), E #84 7584437000) arm (iii′)'s receipt, whole and unlent: `unborn` holds `raftState init`
      -- (`compX_unborn_unlent`)
      ghostVar n.γrl (1 : Qp) false ={⊤}=∗
      ∃ γm' : GName, compDiskF C cfg id P L' ∗ compProtoF (hG := ⟨G, atCtx L'⟩) C id γm')

/-- (F12, E #84 7583522533) **`compCrashCreated.law` holds**: the store at `Create`'s shot is its open arm at `h`,
unsaved, with a server's metadata (`compCreated_row`: the closed and fresh arms, `.none` and the closed form refuted);
the history `[]` the slot holds crashes to an unsaved row (`compCreatedRow_crash`, the `.none` outcome under `False`),
inside the data's crash; the rest is `compCrash_unbornTail` with the slot's `srvWalKeep h`, the receipt (finding 9 (a):
`compX_unborn_unlent` gives `raftState init`) and the payload's `.none` witness, vacuous at the unsaved row (the unsaved WAL's tie and the
backend-removed flag are not needed: the row is unsaved whatever the backend, so the tail's `hUC` is vacuous). -/
theorem compCrashCreated_holds (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) : compCrashCreated.law C cfg id P := by
  intro L L' V' N n h w k b s d ph x hN hk hnp hph hWA hRB
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := (atCtx L).goose_crashGS
  have hN0 := hN
  obtain ⟨hdd, hwa, hR', hgeo, hγbn, hγpn⟩ := hN0
  iintro #Hcf #Hcr #Hos Hrest Hic Hlc Hwr #Hai Hf1 Hf2 Hdf Hun Hrs Hti Hunb #Hids Hbody #HH Htok Harm Hrl
  iunfold compArmCreated at Harm
  icases Harm with ⟨%ha, #Hs, Hq2, Hk, HH0⟩
  rw [← ha] at hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa⟩ := hgeo
  have hpa' : h.dir = srvWalDirOf N.c.dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir :=
    ⟨hpa.1, hia, hpa.2.1, hpa.2.2⟩
  -- the store's open arm at `Create`'s shot: unsaved, a server's metadata
  icases compCreated_row n.a n.γk n.γhw n.γhw2 n.γnm n.γds h ha w k hk hnp $$ [Hwr HH0 Hq2] with ⟨%hc, #Hpo, HH0, -⟩
  · iframe Hwr Hs HH0 Hq2
  -- (hKBnone (C′)) the tie's lineage witness at the unsaved WAL: the shot side, or the unshot one with the backend at a
  -- phase `.none` admits
  ihave HKb : iprop(P.cl.KBshot N.γkb ∨ (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗ (P.cl.at N.γkb).KBnone))
      $$ [Hti]
  · obtain ⟨md, rfl⟩ := hc.1
    isimp only [phaseTie, compX] at Hti
    icases Hti with (⟨-, -, HKs⟩ | ⟨-, HKs⟩ | ⟨%hpn, HKn⟩)
    · ileft; iexact HKs
    · ileft; iexact HKs
    · iright; iframe HKn; ipureintro; exact hpn
  ihave #Hd0 : iprop(letI := h.ext; letI := h.semOk; letI := h.has; WalFs.dirDurable (W := h.W) h.r) $$ []
  · rw [← ha]
    iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
    icases Hai with ⟨-, -, #Hd⟩
    iexact Hd
  iclear Hrs
  -- the WAL row's crash
  have hW : ∀ W' : WalFs.WalGS etcdDistGF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
        WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
        WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
        Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗
        iprop((walHistH h [] true ∗ ⌜∃ id cid : w64, h.md = walMetaEnc id cid⌝ ∗
          WalFs.dirDurable (W := h.W) h.r ∗ Perennial.EtcdGrove.Robust.walPreOk h.toWalA) ∗
          (P.cl.KBshot N.γkb ∨ (⌜Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b⌝ ∗ (P.cl.at N.γkb).KBnone))) ={⊤}=∗
        compRowOutP (hG := ⟨G, atCtx L'⟩) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) { h.toWalA with W := W' } N.c.dd
          (Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b) := by
    intro W'
    dsimp only
    iintro Hcw Hu Hct #Hok Hres Hp Hcp ⟨Hrw, HKb⟩
    iapply compCreatedRow_crash L L' h P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) _ N.c.dd hpa' hr W' $$ Hcw Hu Hct Hok Hres Hp Hcp Hrw HKb
  iapply compCrash_unbornTail C cfg id P L L' (hWA L L') hRB V' N n h ha k b d ph x hN hnp hph _
    (Perennial.EtcdGrove.Robust.phaseOk P.cl.C .none b) (fun e => e) hW
    $$ Hcf Hcr Hos Hrest Hic Hlc Hk [HH0 HKb] Hf1 Hf2 Hdf Hun Hrl Hunb Hids Hbody HH Htok
  iframe HKb
  iframe HH0 Hd0 Hpo
  ipureintro; exact hc.2

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
