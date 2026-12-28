/-
**A first start with the members given or discovered, linked** (a linking module): `bootstrapNewClusterNoWAL`,
`bootstrapCluster`, `bootstrap` and `NewServer` with `v3discovery.JoinCluster`'s linked result. Lean-first (discovery,
2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootContractSrc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_uber_org

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What the discovery branch calls, linked. -/
theorem wp_bootDiscCallees : bootDiscCallees errNe (GF := GF) (hG := hG) where
  info := zap.Logger.wp_Info
  join := v3discovery.wp_JoinCluster
  err := fun x e _ => by
    iintro -
    imodintro
    ipureintro
    exact fun h => nomatch h
  text := types.URLsMap.String.wp_proofText http.URLStringAny_ok _root_.Perennial.fmt.wp_Sprintf _root_.Perennial.sort.wp_Strings
    _root_.Perennial.strings.wp_Join
  str := types.URLsMap.wp_String
  parse := types.NewURLsMap.wp_proof
    (types.parse.wp_proof _root_.Perennial.strings.wp_IndexAny _root_.Perennial.strings.wp_Index) types.NewURLs.wp_linked
  dup := config.wp_CheckDuplicateURL

theorem wp_bootstrapNewClusterNoWALSrc : bootstrapNewClusterNoWAL.specSrcErr errNe True (GF := GF) (hG := hG) :=
  bootstrapNewClusterNoWAL.wp_proofSrcErr errNe True (config.ServerConfig.VerifyBootstrap.specErr_errNe config.ServerConfig.wp_VerifyBootstrap)
    membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
    config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
    types.ID.wp_String (fmt.Errorf.specErr_errNe fmt.wp_Errorf) (fun _ => wp_bootDiscCallees)

theorem wp_bootstrapClusterSrc : bootstrapCluster.specFreshSrcErr errNe True (GF := GF) (hG := hG) :=
  bootstrapCluster.wp_proofFreshSrcErr errNe True wp_bootstrapNewClusterNoWALSrc

theorem wp_bootstrapSrc [MemStorReg GF] [backend.FsNoErrAll] : bootstrap.specSrcRd True true (GF := GF) (hG := hG) :=
  bootstrap.wp_proofSrc True wp_bootstrapSnapshotPre wp_bootstrapBackendFresh wp_bootstrapClusterSrc wp_bootstrapStorage bootstrappedCluster.wp_Finalize wp_bootstrapRaft bootstrappedBackend.wp_Close wp_bootFsTouchData wp_bootFsTouchMember wp_bootFsWalExist config.ServerConfig.wp_MemberDir config.ServerConfig.wp_WALDir config.ServerConfig.wp_PeerDialTimeout rafthttp.wp_NewRoundTripper go_humanize.wp_Bytes zap.Logger.wp_Warn zap.Logger.wp_Info zap.wp_Uint zap.wp_String zap.wp_Int' fmt.wp_ErrorfWrap

/-- `NewServer` at a first start whose members may come from the discovery service: `bootstrap`'s contract is
`bootstrapContractFAt_src` of `wp_bootstrapSrc`. -/
theorem wp_NewServerSrc [HasExt (sha256Ext sha256NoFilter)] :
    NewServer.specGAtA (GF := GF) (hG := hG) bootCfgNew :=
  wp_NewServerGAtAFr

end links

#print axioms wp_bootstrapSrc

end EtcdGrove
end Perennial
