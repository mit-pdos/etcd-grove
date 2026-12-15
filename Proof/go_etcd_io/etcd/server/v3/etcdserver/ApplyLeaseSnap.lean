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
    (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF) :
    Option (ApplyLeaseTicket GF) :=
  if borrow then
    some {
      own := fun s γ E γr g => srvSnapResL lent s E γ γr.raft.raft.cl g (T γr.raft.raft.cl) (Th γr.raft.raft.cl)
      mono := fun s γ E γr a b h => srvSnapResL_mono lent hmono s E γ γr.raft.raft.cl a b h (T γr.raft.raft.cl)
        (Th γr.raft.raft.cl) }
  else none

theorem applySnapTicket_lend (borrow : Bool) (lent : Option (SrvLent GF)) (hmono : SrvLent.monoOpt lent)
    (T : Cluster → TMFam GF) (Th : Cluster → ApplyNames → TMFam GF)
    (s ci : Loc) (γ : ApplyNames) (E : apply.AEnv GF) (γr : ReadNames) (g k : w64) :
    let tk := applySnapTicket borrow lent hmono T Th
    let S := fun a => srvSnapOwnL lent s ci E γr γ a (T γr.raft.raft.cl) (Th γr.raft.raft.cl)
    S g ∗ srvTokRights E k ⊢ applyRights tk s γ E γr g k ∗
      (∀ g' k', ⌜uint.Z g ≤ uint.Z g'⌝ -∗ applyRights tk s γ E γr g' k' -∗ S g' ∗ srvTokRights E k') := by
  cases borrow
  · intro tk S
    iintro ⟨Hs, Hr⟩
    isplitl [Hr]
    · iExactEq Hr; rfl
    iintro %g' %k' %h Hr
    isplitl [Hs]
    · iapply srvSnapOwnL_mono lent hmono s ci E γr γ g g' h (T γr.raft.raft.cl) (Th γr.raft.raft.cl) $$ Hs
    iExactEq Hr; rfl
  cases lent with
  | none =>
    simp only [applySnapTicket, ↓reduceIte, applyRights, srvSnapOwnL]
    iintro ⟨⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩, Hr⟩
    iframe Hres Hr
    iintro %g' %k' %h ⟨Hr, Hres⟩
    iframe Hr
    iexists γm, c
    iframe Hro Ha Hres
    ipureintro
    have : uint.nat g ≤ uint.nat g' := by word
    omega
  | some L =>
    simp only [applySnapTicket, ↓reduceIte, applyRights, srvSnapOwnL]
    iintro ⟨⟨#Hro, Hres⟩, Hr⟩
    iframe Hres Hr
    iintro %g' %k' %h ⟨Hr, Hres⟩
    iframe Hr Hro Hres

end proof
end EtcdGrove
end Perennial
