/- Lean-first (no Rocq counterpart).

**The boot-only statement over the realization `ImgR.I`** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11; design
`notes/crash-dev/design.md` §7, "Statement" and "Realization"). `etcd_bootonly_robust.spec`
(`Spec/.../dist/bootonly/TopLevelRobustness.lean`) proved by `etcdBootOnly_R` (`bootonly/BootOnlyRobust.lean`: the
boot-only program over any realization of the member-disk interface whose laws hold) at `ImgR.I` (`skel/FacadeImage.lean`,
the one realization theorem A's first class also uses, `ThmAImageLinked.lean`), taken at the boot-only realization
`ImgR.bootOnly R` (`skel/FacadeBootOnly.lean`, row F6: its disks never reach an image) with `laws_bootOnly`, in place
of `etcdBootOnly_viaSlot`/`I_slot_laws`. Its only hypothesis is `ImgOpenLaws`: for every member, some `R` meeting
`ImgR.BootHyps` (the K3 obligations of the fresh path: `FreshSpecs`, `BootRest` (the fresh disk's at-rest crash) and
(4) `newServer`); the image-side specs, the committed-log law and `RecRel` at an image are discharged by the
realization. `bootstrap.wp_proof_dist` is not used.

Linking tier (a `*Linked` module): it applies `BootOnlyRobust`'s linking theorems. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeBootOnly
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

/-- **The K3 obligations of the boot-only statement** (`ImgR.BootHyps`, `FacadeBootOnly.lean`; I-F, I-R, I-W, I-B,
`bootstrap.go:52-158`), at every Go context, deployment, bootstrap log, global ghost state, network names, cluster
names and member of a well-formed deployment of the boot-only class (auth off, no lease mode, no auto-compaction:
`server.bootOnlyClass`, `examples/etcd/dist/server/server.go`; `MainBootOnly` returns at once otherwise) under the
receipt bound, the deployment's environment `EtcdEnv d` and FIPS mode off (all in scope where it is used,
`etcdBootOnly_img`; facade finding F3, 2026-12-11: `FreshSpecs.first` is not provable for every deployment; G2 r2,
2026-12-11: law (4)'s core needs `backendUnderQuota`/`diskOk` and `GodebugFips140Off`, as `RestartGlue.lean:402`): some `R` meets them at the start's names (`StartOk`); the realization is
`ImgR.bootOnly R`. -/
def ImgOpenLaws : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (boot : List LogEntry),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (i : Nat),
      d.WellFormed → (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0) →
      receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → crypto.fips140.GodebugFips140Off →
      ∃ R : ImgR etcdDistGF, Robust.MemberDiskI.StartOk c d boot → ImgR.BootHyps R c d boot i

set_option maxHeartbeats 1600000 in
/-- **The boot-only start at `ImgR.I`**: `etcdBootOnly_R` at `ImgR.I (ImgR.bootOnly R)` with each member's `R`
chosen from `ImgOpenLaws`, its laws by `laws_bootOnly`. -/
theorem etcdBootOnly_img [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (hL : ImgOpenLaws)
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
    (fun π c i => ImgR.IB (ImgR.bootOnly (Classical.choose (hL d boot (π := π) c i Hd Hcls hb Henv Hfips))))
    (fun c i hok => laws_bootOnly _ c d boot i (Classical.choose_spec (hL d boot c i Hd Hcls hb Henv Hfips) hok))

end bridge

end Skel

/-! ## The statement -/

section top

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock etcdFsSemOk

/-- **`etcd_bootonly_robust` over `ImgR.I`, from the K3 obligations** (`Skel.ImgOpenLaws`): as
`etcd_bootonly_robust_of_laws`, with `Skel.etcdBootOnly_img` in place of `etcdBootOnly_viaSlot`. -/
theorem etcd_bootonly_robust_img (hL : Skel.ImgOpenLaws) : etcd_bootonly_robust.spec := by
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
      (fun _ hb => Skel.etcdBootOnly_img hL d Hgood.1 Hgood.2 boot Hbf Henv σs Hσs HEnv Hbinlog Hfips hb)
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
