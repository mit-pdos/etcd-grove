/- Lean-first (no Rocq counterpart).

**Law (4) at the boot-only realization, linked** (G2 r2, d4 hSC M1, 2026-12-11): `newServer_law_bootOnly`
(`NewServerFreshLaw4.lean`) at the core's linked triple (`NewServer.wp_specFreshK`, `NewServerFreshCoreLinked.lean`),
`proto.Marshal`'s linked spec and the mvcc names' inhabitant. What `ImgR.BootHyps.newServer` takes: the deployment's
facts, the walk's contract (G1), the stores' `serverRows` laws, raft's lend (`codeR_lend.law`) and the facade's laws
(`Specs/FacadeRun.lean`). A linking module by its name (`*Linked`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshCoreLinked
public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section law4L

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **`ImgR.BootHyps.newServer`** (law (4) at `ImgR.IB (ImgR.bootOnly R)`) from the laws other helpers prove (see the
file header). -/
theorem newServer_law_bootOnly_linked (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (γsd : GName)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hW : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → bootstrap.specFresh (ImgR.bootOnly R) L)
    (hDs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law (ImgR.bootOnly R) L)
    (hWs : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walU.serverRows.law (ImgR.bootOnly R) L)
    (hLend : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; codeR_lend.law (ImgR.bootOnly R) L)
    (hRun : facadeRun.law (ImgR.bootOnly R) c.cnt c.wn c.fs (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hRows : facadeRows.law (ImgR.bootOnly R) (memberClD c d bl).γ (memberIdD d i) γsd)
    (hPfx : dataPfx.law (ImgR.bootOnly R) c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hClId : clId.law (ImgR.bootOnly R) c.γ.cl (memberIdD d i))
    (hDataCl : dataCl.law (ImgR.bootOnly R) (memberClD c d bl).γ.cl)
    (hBuilt : builtC.law (ImgR.bootOnly R)) (hClb : clbNil.law (ImgR.bootOnly R)) (hMade : αwMadeNil.law (ImgR.bootOnly R))
    (hCfg : cfgOk.law (ImgR.bootOnly R) d i)
    (hDn : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      dataNamesOk.law (ImgR.bootOnly R) L c.γ.cl (memberNet c.net (dirD d) c.γ).N.img γsd) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (ImgR.bootOnly R)) c d bl i  :=
  newServer_law_bootOnly R c d bl i γsd Hd Hcls hb Henv Hfips hSO
    (fun L hB hL => NewServer.wp_specFreshK (hG := ⟨G, atCtx L⟩) L (ImgR.bootOnly R) hB hL)
    hW hDs hWs hLend
    (fun L => proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    mvcc.api.mvccApi_names_nonempty_law_holds hRun hRows hPfx hClId hDataCl hBuilt hClb hMade hCfg hDn

end law4L

#print axioms newServer_law_bootOnly_linked

end Skel
end etcd_dist
end EtcdGrove
end Perennial
