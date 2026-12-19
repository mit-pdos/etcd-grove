/- zeldovich-4 (codex-1 #92 7692260028). **X04's six fields at the selected instance** (`hypsSel`): `hyps`
(`RealRowsLinked`) with its `newServer` field from `newServer_law_imageSel_linked` (`Start` at `(stageLink γil,
stagePr, some (1/4))`, `run`'s jobs `selectedBatchWQ`/`selectedSnapWQ`) in place of `newServer_law_image` at the
default `wp_StartL`. Its inputs differ from `hyps`'s in two: the selected walk conclusion `imgRestartSel.law` (for `imgRestart.law`), and
the one assumed input, the crash arm of `applySnapshot` at the instance (`hSnapSel`), both at the member's selected
tickets `memberTickets` (`memberSelectedSeam`, through `builtRE`'s `T`). The selected restart core is linked
(`X04.coreSel`, `RestartNodeSelLinked`). `hyps` is untouched. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4SelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberTicketLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
variable (a : Inputs)
variable [π : NetProtoGS]

/-- I-B, I-S. The member's selected tickets, the seam its backend open chose at the apply names `γA`
(`memberSelectedSeam`): `builtRE`'s `T` at the member. -/
abbrev memberTickets : ApplyNames → RestartSeams etcdDistGF :=
  fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA

/-- I-M (zeldovich-4). `hyps` at the selected instance; see the file header. -/
theorem hypsSel (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (h : StoreLaws (member c d bl i a))
    -- (member-start lead 19, step F) raft's node restarted over the seam's restart input (`newServer_law_image`'s
    -- `hNS`; `codeR_restart.lawSeam` at X04's seam is to discharge it)
    (hns : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (a.seams L γw γd γf).Sd (a.seams L γw γd γf).Pr
        (a.seams L γw γd γf).Qo)
    (himg : imgRestartSel.law (member c d bl i a) a.seams c d i (memberTickets c d bl i a) (memberSelInst c d bl i))
    -- (the one assumed input) the crash arm of `applySnapshot` at the selected instance, at every ticket mode
    (hSnapSel : snapSel.law a.seams (memberTickets c d bl i a) (memberSelInst c d bl i))
    -- (#99 walx, 2026-12-19) the corruption checks (`newServer_law_image*`'s `hCC`, `hPeers`, `hStore`)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hf : newServerFresh.law (ImgR.IB (member c d bl i a)) c d bl i)
    (hst : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i a)) c d bl i)
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) :
    ImgR.Hyps (member c d bl i a) c d bl i where
  specs := specs c d bl i a h
  cmp := skelK_Clb_cmp (memberClD c d bl).γ.cl
  rel := fun x m hm => ⟨rsOf x.σ, dataOf x.D, hm⟩
  fr := fresh c d bl i a Hd Hcls.1 hb h hcU hcR
  newServer := newServer_law_imageSel_linked (member c d bl i a) a.seams c d bl i Hd Hcls hb he hs
    mvcc.api.mvccApi_names_nonempty_law_holds (fun L => coreSel L) hns (memberTickets c d bl i a) (memberSelInst c d bl i) himg
    (by intros; rfl) hSnapSel
    (by exact ⟨rfl, rfl⟩)
    (facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i a))
    (fun L cfg hc => restart_wal_exist c d bl i a L cfg hc) hCC hPeers hStore hf
  start := hst
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
