/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): Theorem A's first class over the K1-based realization** (design §4, §7;
`robust/ThmA.lean`'s `etcdBootCOff_R`). The member-disk interface of each member is `ImgR.I` (`FacadeImage.lean`,
the disk at rest over K1's node), its laws (2), (3), (5) are proved there (`imgR_boot`, `imgR_crash`,
`imgR_restCrash`) from the components' K3 obligations (`ImgR.Specs`) and K1's lemmas; (1) `first`, (4) `newServer`,
(2) at a fresh disk (K2-boot's path) and the relation of the facade's image to K1's (`RecRel`) are the hypotheses
left. `laws_imgR` assembles `MemberDiskI.Laws`; `etcdBootCOff_img` is A's body for the first class over it.

Linking (a `*Linked` module): it applies `ThmA`'s linking theorem `etcdBootCOff_R`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section thm

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **What member `i`'s realization needs besides its components' K3 obligations** (the hypotheses of A's instance):
the components' specs and the committed-log law; the facade's image is K1's (`hRel`); (1) `first`; (2) at a fresh
disk (K2-boot's fresh path, the law's text at `.fresh`); (4) `newServer`. -/
structure ImgR.Hyps [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : Prop where
  specs : R.Specs
  clbP : ∀ C, Persistent (R.K.Clb C)
  clbT : ∀ C, Timeless (R.K.Clb C)
  cmp : Clb_cmp.law R.K.P R.K.Clb
  rel : ∀ x m, R.RecRel (.image x) m → ∃ σ D, m = .image σ D
  first : Robust.MemberDiskI.first.law (ImgR.I R) c d bl i
  fresh : ∀ (L : GooseLocalGS etcdDistGF) (γm : GName),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      nodeBootG (memberClD c d bl).γ.cl srvClusterN (memberClD c d bl).ps (memberClD c d bl).ctxs (memberIdD d i)
        (memberClD c d bl).bl -∗
      (ImgR.I R).disk γm L .fresh -∗ (ImgR.I R).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑Robust.memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (ImgR.I R).code γm L .fresh ∗ (ImgR.I R).keep γm L)
  newServer : Robust.MemberDiskI.newServer.law (ImgR.I R) c d bl i

/-- **The interface's laws for the realization** (`MemberDiskI.Laws`): (2) `imgR_boot`, (3) `imgR_crash`, (5)
`imgR_restCrash` at the deployment's crash premise `etcdCQ`; (1) and (4) from the hypotheses. -/
theorem laws_imgR [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (h : ImgR.Hyps R c d bl i) : Robust.MemberDiskI.Laws (ImgR.I R) c d bl i := by
  haveI := h.clbP
  haveI := h.clbT
  exact {
    first := h.first
    boot := imgR_boot R h.specs (memberClD c d bl) (memberIdD d i) h.rel h.fresh
    crash := imgR_crash R h.specs h.cmp etcdCQ
    restCrash := imgR_restCrash R h.specs (memberClD c d bl) etcdCQ
    newServer := h.newServer }

/-- **Theorem A's first class over the K1-based realization** (`etcdBootCOff_R` at `ImgR.I`): A's body for every
family of realizations whose hypotheses hold, with the canonical dist `Serve`. -/
theorem etcdBootCOff_img [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (Rf : NetProtoGS → List LogEntry → ClusterNames → Nat → ImgR etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      ImgR.Hyps (Rf π boot c i) c d boot i) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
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
  intro G hb Rf hH hServe
  exact etcdBootCOff_R d Hd Hcls σs σc σn Hp Hfips Hmux hb (fun π boot c i => ImgR.I (Rf π boot c i))
    (fun boot c i hok => laws_imgR (Rf _ boot c i) c d boot i (hH boot c i hok)) hServe

end thm

end Skel
end etcd_dist
end EtcdGrove
end Perennial
