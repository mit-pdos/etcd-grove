/- The apply hook retains its original contract when the server records
its logical apply names alongside the physical generation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HookAt

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The names test restricts when a hook can be installed. It preserves
both the post-lock call and the consistent-index update. -/
theorem ciKitOk_withNames (δ : ApplyNames) {q : Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    (h : ciKitOk q CIPc Tripc HkS) :
    ciKitOk q CIPc Tripc (hookWithNames δ HkS) := by
  refine ⟨?_, h.2⟩
  intro γ ci cl TM lw f
  unfold hookWithNames
  split
  · exact h.1 γ ci cl TM lw f
  iintro H
  iexfalso
  iexact H

end Perennial.EtcdGrove
