/- Lend the live writer's installation ticket to the entries of a batch. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyLeaseTicket
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def applySnapTicket (borrow : Bool) (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent)
    (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF)
    (γn : RNNames GF) (q : Qp) : Option (ApplyLeaseTicket GF) :=
  if borrow then
    some {
      own := fun s γ E γr g =>
        iprop(srvSnapResL lent s E γ γr.raft.raft.cl g (T γr.raft.raft.cl) (Th γr.raft.raft.cl) ∗
          ⌜γr.kv.lm = .revocable → SrvLent.rowAt lent E.lpRow γr⌝ ∗ ⌜γn.node = γr.raft.raft⌝ ∗
          □ (⌜γr.kv.lm = .revocable⌝ -∗ srvLeaseWal lent γn s) ∗
          rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent))
      mono := fun s γ E γr a b h => by
        iintro ⟨Hres, Hwal⟩
        iframe Hwal
        iapply srvSnapResL_mono lent hmono s E γ γr.raft.raft.cl a b h (T γr.raft.raft.cl)
          (Th γr.raft.raft.cl) $$ Hres }
  else none

theorem applySnapTicket_lend (borrow : Bool) (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent)
    (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF)
    (s ci : Loc) (γ : ApplyNames) (E : apply.AEnv GF) (γr : ReadNames) (g k : w64)
    (γn : RNNames GF) (q : Qp) (hn : γn.node = γr.raft.raft) :
    let tk := applySnapTicket borrow lent hmono T Th γn q
    let S := fun a => srvSnapOwnL lent s ci E γr γ a (T γr.raft.raft.cl) (Th γr.raft.raft.cl)
    let W := rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent)
    S g ∗ srvTokRights γr.raft E k ∗ srvWalAt lent γn s q γr ⊢ applyRights tk s γ E γr g k ∗
      (∀ g' k', ⌜uint.Z g ≤ uint.Z g'⌝ -∗ applyRights tk s γ E γr g' k' -∗ S g' ∗ srvTokRights γr.raft E k' ∗ W) := by
  cases borrow
  · intro tk S W
    iintro ⟨Hs, Hr, Hw⟩
    isplitl [Hr]
    · iExactEq Hr; rfl
    iintro %g' %k' %h Hr
    isplitl [Hs]
    · iapply srvSnapOwnL_mono lent hmono s ci E γr γ g g' h (T γr.raft.raft.cl) (Th γr.raft.raft.cl) $$ Hs
    isplitl [Hr]
    · iExactEq Hr; rfl
    icases (srvWalAt_iff lent γn s q γr).1 $$ Hw with ⟨Hw, -⟩
    iexact Hw
  cases lent with
  | none =>
    simp only [applySnapTicket, ↓reduceIte, applyRights, srvSnapOwnL, SrvLent.rowAt]
    iintro ⟨⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩, Hr, Hw⟩
    icases (srvWalAt_iff none γn s q γr).1 $$ Hw with ⟨Hw, #Hlease⟩
    isplitl [Hres Hr Hw]
    · iframe Hres Hr Hw Hlease
      isplitr
      · ipureintro; exact fun _ => trivial
      ipureintro; exact hn
    iintro %g' %k' %h ⟨Hr, Hres, -, -, -, Hw⟩
    iframe Hr Hw
    iexists γm, c
    iframe Hro Ha Hres
    ipureintro
    have : uint.nat g ≤ uint.nat g' := by word
    omega
  | some L =>
    simp only [applySnapTicket, ↓reduceIte, applyRights, srvSnapOwnL, SrvLent.rowAt]
    iintro ⟨⟨#Hro, #Hrow, Hres⟩, Hr, Hw⟩
    icases (srvWalAt_iff (some L) γn s q γr).1 $$ Hw with ⟨Hw, #Hlease⟩
    isplitl [Hres Hr Hw]
    · iframe Hres Hr Hw Hlease Hrow
      ipureintro; exact hn
    iintro %g' %k' %h ⟨Hr, Hres, -, -, -, Hw⟩
    iframe Hr Hro Hrow Hres Hw

end proof
end EtcdGrove
end Perennial
