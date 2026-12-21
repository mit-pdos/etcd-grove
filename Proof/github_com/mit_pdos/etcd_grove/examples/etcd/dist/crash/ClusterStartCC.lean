/- Lean-first (no Rocq counterpart).

# The crash cluster start, proved (etcd_safe D6 T7; `notes/etcd-crash-t7.md` § "P4-35")

`clusterStartDCC` (stated S0 in `ClusterStartC.lean`, moved here P4-35): the crash analogue of `clusterStartDC`, for
etcd_safe's `EtcdBootC` and for k8s's `K8sBootC` (`notes/k8s-crash-scope.md`, "Interface check": option (a)). Its
proof composes `clusterStartDC` (at lease mode `.none` and the deployment's compaction setting), P3's
`memberFirst_of_share.law` per member, and P4's `member_crash_boot` (`MemberCrashBoot.lean`, a linking module:
hence this module is listed in `etc/tier-linking.txt`, and `ClusterStartC.lean`, which `MemberCrashBoot` imports for
`memberPcD`, keeps only the definitions).

* `memberShareD_ok`, `memberShares_ok`: the start's `ClusterOk` read off a member's share (pure, the share kept): what
  P4's `Hcok`/`Hγb` take of the names (`clusterStartDC`'s post is not widened: its every member's share has it).
* `clusterStartDCC`: over named hypotheses only, every one a linked result or a law its linking module passes
  (P4's `hboot`, `hcrash`, `hNSF`, `hNSC`, `hServe`, `wp_MarshalBoot`, `hBK`, `hCrashC`, and P3's `hFirst`), at
  T10's backend keeps `KeepB`/`KeepBc` (binders, as in P4 and P6: no instance exists yet).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section share
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- A member's share keeps its names' `ClusterOk` (pure; the share kept). -/
theorem memberShareD_ok (c : ClusterNames) (lm : lease.Mode) (d : Deployment) (ps : List w64)
    (ctxs : List (List w8)) (boot : List LogEntry) (i : Nat)
    (Addr : IProp GF := etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) :
    memberShareD (GF := GF) c lm d ps ctxs boot i Addr ⊢
      memberShareD (GF := GF) c lm d ps ctxs boot i Addr ∗
        ⌜∃ cret : Nat, ClusterOk c ps boot lm cret d.ids d.cfg.auth⌝ := by
  iintro Hs
  iunfold memberShareD at Hs
  icases Hs with ⟨%cret, %Hok, Hr⟩
  isplitl [Hr]
  · iunfold memberShareD
    iexists cret
    isplitr
    · ipureintro; exact Hok
    iexact Hr
  · ipureintro; exact ⟨cret, Hok.1⟩

/-- The members' shares keep their names' `ClusterOk` (pure, when there is a member). -/
theorem memberShares_ok (c : ClusterNames) (lm : lease.Mode) (d : Deployment) (ps : List w64)
    (ctxs : List (List w8)) (boot : List LogEntry) (ms : List Member)
    (Addr : Nat → IProp GF := fun i => etcdAddrAt ((d.members.getD i ⟨go!"", go!"", go!"", false⟩).client) (c.view d.cfg.auth) (d.ids.getD i (W64 0))) :
    ([∗list] i ↦ _m ∈ ms, memberShareD (GF := GF) c lm d ps ctxs boot i (Addr i)) ⊢
      ([∗list] i ↦ _m ∈ ms, memberShareD (GF := GF) c lm d ps ctxs boot i (Addr i)) ∗
        ⌜ms ≠ [] → ∃ cret : Nat, ClusterOk c ps boot lm cret d.ids d.cfg.auth⌝ := by
  cases ms with
  | nil =>
    iintro Hs
    isplitl [Hs]
    · iexact Hs
    · ipureintro; intro h; exact absurd rfl h
  | cons m ms =>
    iintro Hs
    ihave Hs := BigSepL.bigSepL_cons.1 $$ Hs
    icases Hs with ⟨H0, Hr⟩
    ihave H0 := memberShareD_ok c lm d ps ctxs boot 0 (Addr 0) $$ H0
    icases H0 with ⟨H0, %Hok⟩
    isplitl [H0 Hr]
    · iapply BigSepL.bigSepL_cons.2
      iframe H0 Hr
    · ipureintro; intro _; exact Hok

end share

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 1600000 in
/-- **The cluster's start with crashing members** (proved P4-35): for a well-formed deployment `d` of the first
class (auth off, lease mode `.none`, no compaction mode) at the bootstrap log `boot` (`BootFacts`), in `EtcdBootC`'s
environment, from the protocol registry and every member's peer and client addresses unset: the cluster's names `c`
(their KV start log the empty one, lease mode `.none`, no compaction, their lessor and auth names injective), the
cluster's persistent facts (`clusterFactsOf c false`), the client's `etcdKV` at the boot state, every member's client
address fact at the view `c.view false`, every member's lessor slot (all as `clusterStartDC`'s post at these
parameters), and, per member `i` (`m = d.members[i]`), its program `serverProg d i` safe in every generation from
`memberPcD c d boot i` (`EtcdBootC`'s `Net.CrashBootWpGT`, by P4) and its first generation's `memberPcD c d boot i L`
from a start state `σ` with `ServerStart m σ`, the machine's file start resources and the empty package state (by
P3, from the member's share). Over named hypotheses only, which its linking module passes, quantified over the
names `c` the start chooses and the member `i`:
* P4's (`member_crash_boot`'s, see there): `hboot` (P3's `memberGen_boot.law`), `hcrash` (P6's
  `memberGenS_crash_law_holds` at `etcdCQ`), `hNSF`/`hNSC` (`NewServer.arm.law` at the generation's custody, one-spec M3,
  its `fresh` and `crashed` cases, hNS H1; until then `NewServer.crashAware_dist.law`),
  `hServe` (`Serve_dist.specCanonOffNone`, `specCanon`'s instance at auth off, `.none`, no workload), `wp_MarshalBoot`, `hBK` (hNS H3: the open law `bootstrap.firstK.law`; until then
  `wp_bootstrap_dist`, `bootstrap.wp_proof_dist`), and `hCrashC`
  (`bootstrap.specCrashContract`, proved by S5: the server Link's `wp_bootstrapCrashContract`; until M-1 the interim law C-I2);
* `hFirst`: P3's `memberFirst_of_share.law` (the first generation from the start's share), not proved yet.
`KeepB`/`KeepBc` (T10's open and closed backend keeps) are binders, at which `hcrash`, `hNSF` and `hNSC` are stated. -/
theorem clusterStartDCC [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hboot : ∀ (c : ClusterNames) (i : Nat) (L : GooseLocalGS etcdDistGF),
      memberGen_boot.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (memberClD c d boot) (memberCfgD d i) (memberIdD d i))
    (hcrash : ∀ (c : ClusterNames) (i : Nat),
      memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
          (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc)
          KeepB KeepBc)
        etcdCQ)
    (hNSF : ∀ (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hNSC : ∀ (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.armE.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hFirst : ∀ (c : ClusterNames) (i : Nat), memberFirst_of_share.law c d boot i)
    -- (#99 boot8) the #99 premises, bundled (`member_crash_boot`'s): on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap (fun m => [m.peer, m.client]), addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c false ∗
        etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        clientSvcFacts (cmsD d) (c.view false) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        -- (env80, lean's pin) at any process environment `env` with `ETCD_VERIFY` and the binary-log filter unset
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (memberPcD (GF := etcdDistGF) c d boot i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ memberPcD (GF := etcdDistGF) c d boot i L) := by
  obtain ⟨ha, hlm, hcmp⟩ := Hcls
  have hne : d.members ≠ [] := Hd.members.1
  have hcs := clusterStartDC (GF := etcdDistGF) d Hd boot Hbf (by unfold etcdSteps at Hrb; omega) .none
    (nomatch ·) (cretOf d) (cretOf_bootCfg Hd) (cretOf_auth Hd)
  simp only [ha, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at hcs
  iintro #Hreg Hs
  imod hcs $$ Hreg Hs with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, Hms⟩
  ihave Hms : [∗list] i ↦ _m ∈ d.members, memberShareD (GF := etcdDistGF) c .none d (distPs d) (distCtxs d) boot i $$ [Hms]
  · iExactEq Hms; rw [ha]
  ihave Hms := memberShares_ok c .none d (distPs d) (distCtxs d) boot d.members $$ Hms
  icases Hms with ⟨Hms, %Hok⟩
  obtain ⟨cret', Hok⟩ := Hok hne
  rw [ha] at Hok
  obtain ⟨hlog, hlmc, hcret, hinj⟩ := Hc
  have Hcok : memberClOk (memberClD c d boot) := by
    simp only [memberClOk, memberClD, memberClOf]
    exact ⟨Hok.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.1, Hok.2.2.2.2.1, hlog, Hok.1, Hok.2.2.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.2.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot :=
    ⟨Hok.2.2.1, by rw [Hok.2.2.1]; exact Hok.2.1⟩
  imodintro
  iexists c
  isplitr
  · ipureintro; exact ⟨hlog, hlmc, hcret, hinj⟩
  isplitr
  · iexact Hcf
  isplitl [Hetcd]
  · iexact Hetcd
  isplitr
  · iexact Hcs
  isplitr
  · iexact Hsl
  isplitr
  · ipureintro
    intro i m env hm hE hB
    exact member_crash_boot d Hd ⟨ha, hlm, hcmp⟩ boot Hbf Henv env hE hB Hfips Hmux c i m hm Hcok KeepB KeepBc
      (hboot c i) (hcrash c i) (hNSF i) (hNSC i) hServe wp_MarshalBoot hBK hCrashC Hγb hCL
  iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hms
  iintro Hsh %L %σ %hL %hth %hS Hfs Hgs
  iapply (hFirst c i L m σ hL hm hS) $$ Hsh Hfs Hgs

end crash

end etcd_dist
end EtcdGrove
end Perennial

end
