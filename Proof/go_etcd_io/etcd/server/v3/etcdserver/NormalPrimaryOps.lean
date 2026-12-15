/- A primary request lends the member recovery ticket to the commit callback. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF



@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section variants
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


def primaryTicket (tk : Option (ApplyLeaseTicket GF)) (s : Loc) (γ : ApplyNames) (E : apply.AEnv GF)
    (γr : ReadNames) (i : w64) : IProp GF :=
  match tk with
  | none => iprop(True)
  | some t => t.own s γ E γr i

theorem applyRights_ticket (tk : Option (ApplyLeaseTicket GF)) (s : Loc) (γ : ApplyNames) (E : apply.AEnv GF)
    (γr : ReadNames) (i ci : w64) :
    applyRights tk s γ E γr i ci ⊣⊢ srvTokRights γr.raft E ci ∗ primaryTicket tk s γ E γr i := by
  cases tk
  · unfold applyRights primaryTicket
    constructor
    · iintro H; iframe H
    · iintro ⟨H, -⟩; iexact H
  · constructor <;> (iintro H; iExactEq H; rfl)

theorem lpCl_frame (P Q Post R : IProp GF) (B : mvcc.KBReal) (ck : GName) (cl : w64) :
    R ∗ apply.lpCl P Q Post B ck cl ⊢ apply.lpCl P Q iprop(Post ∗ R) B ck cl := by
  unfold apply.lpCl
  iintro ⟨HR, H⟩ %st Hb Hq Hd
  imod H $$ %st Hb Hq Hd with ⟨%hc, Hb, Hk, Hd, H⟩
  imodintro; iframe Hb Hk Hd %hc
  iintro %v %hv Hk Hd
  imod H $$ %v %hv Hk Hd with ⟨Hd, %Qd, Hq, H⟩
  imodintro; iframe Hd
  iexists Qd; iframe Hq
  iintro Hq Hd
  imod H $$ Hq Hd with ⟨Hp, Hpost, Hd⟩
  imodintro; iframe Hp Hpost HR Hd

/-- The writer supplies the action only for an actual revocable claim.
The action consumes the apply state after the hook has closed. -/
def NormalPrimaryOps (tk : Option (ApplyLeaseTicket GF))
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp) (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMsc : Cluster → TMFam GF) (TMsch : Cluster → ApplyNames → TMFam GF) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (member : w64) (Rest : IProp GF),
    γr.kv.lm = .revocable → m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
    apply.dispatchKind rq = .leasePrimary → rq.leasePrimary = some member →
    uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1 → uint.Z γr.kv.c0 < uint.Z m.index →
    uint.Z (kvClaim γr.kv A) + 1 < 2 ^ 64 →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls)
        (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗
      kvInv γr.raft γr.kv ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗ £ 1 ⊢ |={⊤}=>
      ∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ E.lpForce member (kvClaim γr.kv A + W64 1) B
        iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ Rest) ∗ primaryTicket tk s γ E γr m.index)

end variants
end EtcdGrove
end Perennial
