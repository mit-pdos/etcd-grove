/- At startup the hook refers to the server's own names. At the end of a
snapshot job the updated backend has those same logical names. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookNames
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- At construction, anchoring the hook to the initial names is an equality. -/
theorem isServerBuiltCL_withNames (lent : Option (SrvLent GF)) (C : AuthC)
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF) (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF) (qo : Option Qp)
    (TMs : TMFam GF) (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (MS : IProp GF) :
    isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs
      (hookWithNames γ HkS) CIP MS =
    isServerBuiltCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW Lk PrW qo TMs HkS CIP MS := by
  simp only [isServerBuiltCL, srvBuiltRCL, srvFieldsBuilt, hookWithNames,
    ite_true]

/-- Recover the identity for the next job directly from the actual swap
postcondition. The clock, ticket, and backend resources pass through. -/
theorem srvSnapAppliedCrash_withNames (δ : ApplyNames)
    (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (d : mvcc.KBReal) (A' : List EntryModel) (dd : GoString)
    (S : SrvStore GF) (γn : NetNames GF) (t : Loc) (c : TrN GF) (idm : w64) (lp al ast cl : Loc)
    (Lk : TLink GF) (qo : Option Qp)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMs : TMFam GF) (be : Loc → apply.AEnv GF → GName → IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF) (hγ : γ = δ.withPh γ.ph) :
    srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' dd S γn t c idm lp al ast cl Lk qo prs CIP HkS TMs be Chan ⊢
    srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' dd S γn t c idm lp al ast cl Lk qo prs CIP
      (hookWithNames δ HkS) TMs be Chan := by
  unfold srvSnapAppliedCrash
  iintro ⟨%γ', %TM', %E', %b', %st', %d', %x', %cs', %l, %i, %J, %h, Hsrv, Hrest⟩
  iexists γ', TM', E', b', st', d', x', cs', l, i, J
  isplitr; · ipureintro; exact h
  isplitr [Hrest]
  · iapply (isServerM_withNames δ s γ' ci TM' E' ρ γr _ Lk (prs γr k0 γ'.ph.ls) CIP HkS TMs).2
    iframe Hsrv
    ipureintro
    exact beSucc_withNames hγ h.1
  iexact Hrest

end Perennial.EtcdGrove
