/- T2 diagnostic (zeldovich-4, 2026-12-12), outside the library: the W18/D19/D34 choices of
`skel/ImgRCode.lean` have exactly the types X04 consumes (X04.Inputs' codeWF/codeDF; the born store's
crash law's hDet at X04's image and eqD). No hole here. Run with lake env lean after building
RealRowsLinked and ImgRCode. -/
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- W18 at the member: the same location, cluster and snapshot names as `X04.codeW`. -/
def T2.codeWF : GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeWFM (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i) (memberDataNU c d bl i).γsd

/-- D19 at the member: the same data names, image and eqD as `X04.extra`'s `CodeDB`, at the lower bound `lb`. -/
def T2.codeDF (lb : GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF) :
    GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF :=
  codeDFM (memberDataNU c d bl i) (X04.image c d bl) X04.sameImage lb

/-- The inputs with W18 and D19 chosen; the lower bound and seams (W24, W27) still open. -/
def T2.inputs (lb : GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF) (seams : RestartSeams etcdDistGF) :
    X04.Inputs := ⟨T2.codeWF c d bl i, T2.codeDF c d bl i lb, lb, seams⟩

/-- D34 at the member's image and X04's eqD, in the exact form `dataStoreB_crashCore` takes. -/
theorem T2.hDet (L' : GooseLocalGS etcdDistGF) :
    ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), X04.image c d bl L' k D1 -∗ X04.image c d bl L' k D2 -∗
      ⌜X04.sameImage D1 D2⌝) := by
  unfold X04.image X04.sameImage
  exact srvImageM_hDet (hG := ⟨G, atCtx L'⟩) (memberClD c d bl).γ

end Perennial.EtcdGrove.etcd_dist.Skel
#print axioms Perennial.EtcdGrove.etcd_dist.Skel.T2.hDet
