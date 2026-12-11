/- Lean-first (no Rocq counterpart).

**The boot-only statement over the developer's realization `I_dev`** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11;
design `notes/crash-dev/design.md` §7, "Statement" and "Realization"). `etcd_bootonly_robust.spec`
(`Spec/.../dist/bootonly/TopLevelRobustness.lean`) proved by `etcdBootOnly_R` (`bootonly/BootOnlyRobust.lean`: the
boot-only program over any realization of the member-disk interface whose laws hold) at `I_dev` (`skel/Facade.lean`)
and `I_dev_laws`, in place of `etcdBootOnly_viaSlot`/`I_slot_laws`. Its only hypothesis is `DevOpenLaws`: for every
member, some realization parameters `P` (the stores' interfaces, their representations at rest, the rows, K1's model
and maps) meeting `DevLaws` (the K3 obligations, `skel/Facade.lean`). `bootstrap.wp_proof_dist` is not used.

Linking tier (a `*Linked` module): it applies `BootOnlyRobust`'s linking theorems. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Facade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.BootOnlyRobust

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

namespace Skel

section bridge

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **The K3 obligations of the boot-only statement** (`DevLaws`, `skel/Facade.lean`), at every Go context,
deployment, bootstrap log, global ghost state, network names, cluster names and member: some realization parameters
`P` meet them at the start's names (`StartOk`). -/
def DevOpenLaws : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (boot : List LogEntry),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (i : Nat),
      ∃ P : DevP etcdDistGF, Robust.MemberDiskI.StartOk c d boot → DevLaws P c d boot i

set_option maxHeartbeats 1600000 in
/-- **The boot-only start at `I_dev`**: `etcdBootOnly_R` at `I_dev` with each member's parameters chosen from
`DevOpenLaws`, its laws by `I_dev_laws`. -/
theorem etcdBootOnly_dev [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (hL : DevOpenLaws)
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (σs : List state)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (bootServers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), ([] : List (Expr × state))[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ bootServers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ ([] : List (Expr × state)), Ps j := by
  intro G hb
  exact etcdBootOnly_R d Hd Hcls boot Hbf Henv σs Hσs HEnv Hbinlog Hfips hb
    (fun π c i => I_dev (memberClD c d boot) (memberIdD d i) (Classical.choose (hL d boot (π := π) c i)))
    (fun c i hok => I_dev_laws _ c d boot i (Classical.choose_spec (hL d boot c i) hok))

end bridge

end Skel

/-! ## The statement -/

section top

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock etcdFsSemOk

/-- **`etcd_bootonly_robust` over `I_dev`, from the K3 obligations** (`Skel.DevOpenLaws`): as
`etcd_bootonly_robust_of_laws`, with `Skel.etcdBootOnly_dev` in place of `etcdBootOnly_viaSlot`. -/
theorem etcd_bootonly_robust_dev (hL : Skel.DevOpenLaws) : etcd_bootonly_robust.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs g Hσs HEnv Hbinlog Hfips
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ bootServers d σs ++ ([] : List (Expr × state)) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    intro m hm
    simp only [List.append_nil, bootServers, List.mem_mapIdx] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    have hi' : i < d.members.length := Hσs.1 ▸ hi
    exact (Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)).1
  by_cases Hgood : d.WellFormed ∧ (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
      (bootServers d σs) [] g etcdThreads etcdSteps 0 (Nat.zero_le _) Hgood.1.addrs.1 Hgood.1.addrs.2 Hfs
      (fun _ hb => Skel.etcdBootOnly_dev hL d Hgood.1 Hgood.2 boot Hbf Henv σs Hσs HEnv Hbinlog Hfips hb)
  · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
      (bootServers d σs) [] g etcdThreads etcdSteps 0 (Nat.zero_le _) List.nodup_nil (by simp) Hfs
      (fun _ hb => ?_)
    iintro -
    imodintro
    iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
      (fun _ => (iprop(True) : IProp etcdDistGF))
    isplitr
    · ipureintro
      intro i m hm
      simp only [bootServers, List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hbl := Hbinlog σ (List.mem_of_getElem? hσ)
      exact crashBootBad_of_wp _ _
        (fun L hL hE => bootOnlyBadWp d Hgood Hfips i L hL ((congrFun hE _).trans hbl))
    isplitr
    · ipureintro
      intro j m hm
      simp at hm
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
        iintro - %L %_ %_ - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
      iempintro

end top

end etcd_dist
end EtcdGrove
end Perennial
