/- Lean-first (no Rocq counterpart).

# A: the first class boots with crashing members (etcd_safe D6, task A; `notes/etcd-crash-t7.md` § "A-1")

`etcdBootCOff_holds`: `EtcdBootCAt`'s body (`MemberCrashBoot.lean`) for the first class (auth off, lease mode
`.none`, no auto-compactor: `sint.Z d.cfg.retention = 0`, so compacting clients are in it, the `cmp` removal's A2,
2026-12-06; until then no compaction mode), at the concrete backend keeps (`BackendKeep.lean`), over the laws still open, as
hypotheses. The start: the registry (`netProto_alloc`),
`clusterStartDCC` (the members: their generations by P4, their first generation by P3) and `etcd_start_stable` (the
stable machines' shares, as `etcd_start`'s), the stable machines by `orchBoot`/`nodeBoot`. Listed in
`etc/tier-linking.txt` (it applies the linking modules' `clusterStartDCC`, `memberGen_boot_law_holds`,
`memberFirst_of_share_law_holds`).

**What the deployment's clients do** (scope limits of theorem A, to lift later; E's ruling on #92, 2026-12-11;
`notes/crash-dev/kveq.md`, S-R0/S-CH/S-C0/S-AU; S-DG): no `Range` at an explicit revision inside a write `Txn` (S-R0: every get
of a committed txn at revision 0, which the verified proposers' plain log keeps, `plainLogOn`); no alarm ever active
(S-CH: one apply chain, `alarmChain true false false`, pinned by `kvInv`); no committed cluster-version downgrade
(S-DG: no `DowngradeInfoSet`, every `ClusterVersionSet` at a valid version not above the server's, `clusterVerLogOk`,
`notes/crash-dev/scope-S-DG.md`, discharged from `logShape`); no `Compaction` at revision 0 (S-C0: `compactPropOk`'s
`1 ≤ r`, `EtcdServer.Compact.spec`'s premise; decided D72, ledger 2026-12-12: at the pinned etcd `Compact(0)` is a
real divergence, `issues/etcd-restore-scheduled-compact-zero.md`, so it stays out, as a precondition every caller
discharges: the dist client's `RunCompact` compacts at a put's revision minus one, `≥ 1`, and this class runs no
auto-compactor; lifted only by the pin bump to the fork's restore fix); and no committed admin (auth) request: no user, role or `AuthEnable` entry (S-AU: the deployment is auth off,
`d.cfg.auth = false`, and the m5a off permits propose none, `kvInv`'s `γk.au = false → noAdminAbove`; real etcd accepts
`UserAdd`/`RoleAdd` with auth disabled; `notes/crash-dev/kveq-auth-row.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartCC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstF0
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstFT
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBootHolds
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstShare
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 1600000 in
/-- **A: the first class boots with crashing members** (design §4.5, task A): `EtcdBootCAt`'s body at a
deployment `d` of the first class (auth off, lease mode `.none`, no compaction mode), at T10's concrete backend keeps
`bkImage.KeepB`/`bkImage.KeepBc` (`BackendKeep.lean`; A-2, 2026-12-03: until then binders), over the laws still open,
quantified over the protocol registry `π` and the bootstrap log `boot` the proof chooses (and, as in
`clusterStartDCC`, the names `c` and the member `i`):
* `hF0e`: B4-F's `n = false` case with the backend open (`e = true`), `memberFirstCrashF0e.law` (named law, unproved,
  deferred to the crash-aware first `NewServer`; B4 S26, 2026-12-04: until then `hF0`, the whole `n = false` case, whose
  `e = false` case is now proved, `memberFirstCrashF0_law_holds`; B4 S6: `hB4`, B4 at the first generation's keep,
  split into B4-F, whose `n = true` case is proved, `memberFirstCrashF_law_holds`, and B4-R);
* (`hNT`, 2026-12-05: the WAL's never-torn wand at a first start's crash before any `Save`, `walNotTornBoot.law`, is
  no longer a hypothesis: WT-1's route (1), the clean incarnation, proves it inside `memberFirst_walCrash`);
* `hR`: B4-R, `memberFirstCrashR.law` (a restart before `newRaftNode`, and the pre-boot case; named law, unproved);
* `hNSF`, `hNSC`: `NewServer.arm.law` at the generation's custody and the concrete keeps, its `fresh` and `crashed`
  cases (hNS H1, 2026-12-07: until then one hypothesis `hNS` over every directory state; its `stopped` case is proved,
  `NewServer.arm_law_gen_stopped`; one-spec M3, 2026-12-06; until then `NewServer.crashAware_dist.law`) (law now,
  crash-aware later: the user's decision);
* `hServe`: `Serve_dist.specCanonOffNone` (`Serve_dist.specCanon`'s instance at auth off, `.none`, no workload; proved
  over `kvNR.law` by `Serve_dist.specCanonOffNone_of_kvNR`);
* `hCrashC`: `bootstrap.specCrashContract` (proved by S5, the server Link's `wp_bootstrapCrashContract`);
* `hBK`: `bootstrap.firstK.law` (hNS H3, 2026-12-07; coordinator-E #84 7469560227 Q1), the first start's crash-mode
  contract over the keep slot at the dist shape, for `(gen, fresh)`'s `bootContract` (`bootstrapContractK`); open law,
  discharged by H7 (the contract proved from `bootstrap`'s cores); until then the first start used `bootstrap`'s plain
  contract from the axiom `bootstrap.wp_proof_dist`, which theorem A no longer uses.
T7's crash law with the stopped case (`clusterStartDCC`'s `hcrash`) is P6 (`memberGenS_crash_law_holds`) from the
WAL's W1 (`hQ`, `etcdCQ`'s second conjunct since 2026-12-03; until then a hypothesis of A, false), B4 (from `hF0`
and `hR`, `memberFirstCrash_split`), bbolt's
`hA1` (`etcdCQ`'s first conjunct) and T10's law at both keeps (proved: `memberBackend_law_KeepB`/`_KeepBc`).
P3's laws are proved (`memberGen_boot_law_holds`, `memberFirst_of_share_law_holds`); `proto.MarshalBootConfChange` is
lean's linked `wp_MarshalBootConfChange`. -/
theorem etcdBootCOff_holds [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashF0e.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) →
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashR.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) →
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.fresh ctxs)) →
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (w : DirImage),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.crashed w)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb hF0e hR hNSF hNSC hServe hCrashC hBK
  have hrb62 : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at hb; omega⟩
  -- P6 at the concrete keeps: `hB`/`hBc` are proved (`memberBackend_law_KeepB`/`_KeepBc`); bbolt's `hA1` and the
  -- WAL's `hQ` are `etcdCQ`'s two conjuncts
  have hcrash : ∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
          (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
            (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
          (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
        etcdCQ := fun boot c i =>
    have hS := memberCrash.memberFirstCrash_split _ _ _ _ _ etcdCQ
      (memberCrash.memberFirstCrashF_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1)
        (bkImage.memberBackend_law_KeepB _ _) bkImage.memberBackendF_law_KeepB
        (memberCrash.memberFirstCrashF0_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          (hF0e boot c i))
        (memberCrash.memberFirstCrashFTP_law_holds _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          bkImage.memberBackendF_law_KeepB)) (hR boot c i)
    memberCrash.memberGenS_crash_law_holds _ _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) hS.1 hS.2
      (bkImage.memberBackend_law_KeepB _ _) (bkImage.memberBackend_law_KeepBc _ _)
  obtain ⟨boot, Hbf, Henv, Hexp, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ := Hp
  obtain ⟨ha, hlm, hcmp⟩ := Hcls
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  have hcs := clusterStartDCC d Hd ⟨ha, hlm, hcmp⟩ boot Hbf Henv Hfips Hmux hb (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G))
    (fun c i L => memberGen_boot_law_holds (hG := ⟨G, atCtx L⟩) _ _ _) (hcrash boot) hNSF hNSC hServe
    (fun L => _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange (hG := ⟨G, atCtx L⟩))
    (fun L => hBK L) hCrashC
    (fun c i => memberFirst_of_share_law_holds Hd ha hb c boot i)
  imod hcs $$ Hreg Hm with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, %Hwp, Hfirst⟩
  obtain ⟨hlog, hlmc, hcmpc, hcret, hinj⟩ := Hc
  imod (etcd_start_stable (GF := etcdDistGF) d Hd ha boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c
      ⟨hlog, by rw [hlmc, hlm], hcmpc, hcret, hinj⟩) $$ Hreg [Hcf] [Hetcd] [Hcs] [Hsl] Hn
    with ⟨%ρ, HO, HN⟩
  · iexact Hcf
  · iexact Hetcd
  · iexact Hcs
  · iexact Hsl
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  have hcl : (clients d σc).length = d.workloads.length := by simp [clients, Hσc.1]
  have hW := workloads_length_le Hd
  have hN := nodeList_length_lt Hd
  -- each member's start state: the member's `ServerStart`
  have hst : ∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
      ∃ (hi : i < d.members.length), m = (serverProg d i, σs[i]'(by rw [Hσs.1]; exact hi)) ∧
        ServerStart d.members[i] σs[i] := by
    intro i m hm
    unfold servers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi : i < d.members.length := by rw [← Hσs.1]; exact hiσ
    exact ⟨hi, rfl, Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)⟩
  imodintro
  iexists (fun i => memberPcD (GF := etcdDistGF) c d boot i),
    (fun j => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
  isplitr
  · ipureintro
    intro i m hm
    obtain ⟨hi, rfl, -⟩ := hst i m hm
    exact Hwp i d.members[i] _ (List.getElem?_eq_getElem hi) (HEnv _ (List.getElem_mem _))
      (Hbinlog _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))))
  isplitr
  · ipureintro
    intro j m hm
    rcases Nat.lt_or_ge j d.workloads.length with hj | hj
    · rw [List.getElem?_append_left (by omega)] at hm
      unfold clients at hm
      rw [List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
      show Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d j) σ
        (startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
      rw [startShares_orch (by omega), ← orchShareF_at d j (by omega)]
      exact orchBoot d Hfips j σ
        (Hbinlog _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hσ)))) ρ
    · obtain ⟨n, rfl⟩ : ∃ n, j = d.workloads.length + n := ⟨j - d.workloads.length, by omega⟩
      rw [List.getElem?_append_right (by omega), hcl, Nat.add_sub_cancel_left] at hm
      unfold nodeMachines at hm
      rw [List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
      have hn : n < d.nodeList.length := by
        have := (List.getElem?_eq_some_iff.1 hσ).1
        simp [Hσn.1] at this
        omega
      show Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n) σ
        (startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + (d.workloads.length + n)))
      rw [← Nat.add_assoc, startShares_node, ← nodeShareF_at d n (by omega)]
      exact nodeBoot d Hfips n σ
        (Hbinlog _ (List.mem_append_right _ (List.mem_of_getElem? hσ))) ρ
  isplitl [Hfirst]
  · ihave Hfirst := (BigSepL.bigSepL_mono
      (Ψ := fun i _ => iprop(∀ (L : GooseLocalGS etcdDistGF) (σ : state),
        ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
        ⌜∃ (hi : i < d.members.length), ServerStart d.members[i] σ⌝ -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
        ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ memberPcD (GF := etcdDistGF) c d boot i L))
      (fun {i m} hm => by
        iintro H %L %σ %hL %hth %hS Hfs Hgs
        obtain ⟨hi, hS⟩ := hS
        have hm' := List.getElem?_eq_some_iff.1 hm
        obtain ⟨-, rfl⟩ := hm'
        iapply H $$ %L %σ %hL %hth %hS Hfs Hgs)) $$ Hfirst
    ihave Hfirst := cls_bigSepL_idx _ d.members (servers d σs) hsl.symm $$ Hfirst
    iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfirst
    iintro H %L %hL %hth Hfs Hgs
    obtain ⟨hi, rfl, hS⟩ := hst i m hm
    iapply H $$ %L %_ %hL %hth %(⟨hi, hS⟩ : ∃ (hi : i < d.members.length), ServerStart d.members[i] _) Hfs Hgs
  · iapply BigSepL.bigSepL_append.2
    isplitl [HO]
    · iapply (cls_bigSepL_idx (fun j => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
        d.workloads (clients d σc) hcl.symm) $$ HO
    · rw [hcl]
      iapply (cls_bigSepL_idx
        (fun n => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + (n + d.workloads.length)))
        d.nodeList (nodeMachines d σn) (by simp [nodeMachines, Hσn.1]))
      iapply (BigSepL.bigSepL_mono
        (Φ := fun n _ => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + d.workloads.length + n))
        (fun {n x} _ => by rw [Nat.add_assoc, Nat.add_comm d.workloads.length n])) $$ HN
