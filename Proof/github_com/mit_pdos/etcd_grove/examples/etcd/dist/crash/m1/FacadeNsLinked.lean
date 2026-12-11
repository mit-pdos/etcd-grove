/- Lean-first (no Rocq counterpart).

**Milestone 1, law (4) at the facade's realization, linked** (etcd-grove-d4 hSC, group "facade", 2026-12-11; rows G1,
G2). `newServer_law_bootOnly_linked` (G2's wrapper, `skel/NewServerFreshLaw4Linked.lean`) at member `i`'s boot-only
realization over `m1Parts c d bl i img` at the network's image predicate `img = (memberNet …).N.img`, with:
* the walk's contract (G1, `bootstrap.specFresh_holds`) over `walkF.hyps`: the Go callees that move no store (the
  etcdserver Link's linked results; `bootstrapCluster` linked here over its one pending callee,
  `config.ServerConfig.advertiseMatchesCluster`), the WAL store's operations (`walU_*_spec` over the walfs Link,
  `walU_create_specL` over the two #92 model gaps), the data store's (`dataU.*_holds` over the walfs `TouchDirAll`, the
  etcdserver `removeBackendDurably`), the maps' laws (`skelK_IF_*`), the masks and the WAL's mark;
* the stores' server rows (`walU_serverRows`), raft's lend (`facadeI_codeRLend`) and the facade's laws (`facadeL_*`,
  `walOf_madeNil`).
What is still owed is `M1Left` (each field names its row and owner). Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeTopLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshLaw4Linked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshMaps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWalkG
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUCreateLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalURows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouchS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemoveWp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section callees
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapCluster`, linked over its one pending callee** (`config.ServerConfig.advertiseMatchesCluster`, pending in
the etcdserver Link: `etc/link-lean-first-server.txt:1113`); the Link's `wp_bootstrapCluster` takes all ten pending
hypotheses of its section. -/
theorem m1_wp_bootstrapCluster [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG)) :
    bootstrapCluster.spec (GF := GF) (hG := hG) :=
  bootstrapCluster.wp_proof
    (bootstrapNewClusterNoWAL.wp_proof
      (config.ServerConfig.VerifyBootstrap.wp_proof config.ServerConfig.wp_hasLocalMember hAdv config.wp_CheckDuplicateURL
        types.URLsMap.wp_String config.ServerConfig.wp_ShouldDiscover fmt.wp_Errorf)
      membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
      config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
      types.ID.wp_String fmt.wp_Errorf)
    wp_bootstrapClusterWithWAL

/-- **The fresh walk's Go callees** (`walkF.callees`), linked; `bootstrapCluster` over `advertiseMatchesCluster`. -/
theorem m1_walkCallees [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [MemStorReg GF]
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := GF) (hG := hG)) :
    etcd_dist.Skel.walkF.callees (GF := GF) (hG := hG) :=
  ⟨m1_wp_bootstrapCluster hAdv, wp_bootstrapRaft, config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir,
    config.ServerConfig.wp_PeerDialTimeout, rafthttp.wp_NewRoundTripper, go_humanize.wp_Bytes, zap.Logger.wp_Warn,
    zap.wp_Error, zap.Logger.wp_Info, zap.wp_Uint, zap.wp_String, zap.wp_Int', fmt.wp_ErrorfWrap, wp_marshalWALMetadata,
    membership.RaftCluster.wp_IDFrac⟩

end callees

end EtcdGrove
end Perennial
