/- Keep each ordinary machine's linear resources at its original index.
   A replacement may use the new shared registration, as may the last machine. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.NodeLinked

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.readlaunch
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable [G : GooseGlobalGS .hasLC etcdDistGF]

theorem bootFrom {P Q : IProp etcdDistGF} {e : Expr} {σ : state}
    (h : P ⊢ Q) (hw : DistBootWpSLT etcdThreads 0 etcdSteps e σ Q) :
    DistBootWpSLT etcdThreads 0 etcdSteps e σ P := by
  intro hG hg hl lo rb ht
  exact h.trans (hw hG hg hl lo rb ht)

variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions] [π : NetProtoGS]

theorem addMachine (xs ys : List (Expr × state)) (z : Expr × state)
    (hlen : xs.length = ys.length) (P : Nat → IProp etcdDistGF) (X : IProp etcdDistGF)
    (hy : ∀ j m, ys[j]? = some m →
      DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 iprop(P j ∗ X))
    (hz : DistBootWpSLT etcdThreads 0 etcdSteps z.1 z.2 X) :
    ([∗list] j ↦ _m ∈ xs, P j) ∗ □ X ⊢
      ∃ Ps : Nat → IProp etcdDistGF,
        ⌜∀ (j : Nat) (m : Expr × state), (ys ++ [z])[j]? = some m →
          DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
        [∗list] j ↦ _m ∈ ys ++ [z], Ps j := by
  iintro ⟨H, #HX⟩
  iexists (fun j => if j = ys.length then X else iprop(P j ∗ X))
  isplitr
  · ipureintro
    intro j m hm
    by_cases hj : j < ys.length
    · rw [List.getElem?_append_left hj] at hm
      simp only [ite_eq_right (Nat.ne_of_lt hj)]
      exact hy j m hm
    have := (List.getElem?_eq_some_iff.1 hm).1
    simp only [List.length_append, List.length_singleton] at this
    have he : j = ys.length := by omega
    subst j
    rw [List.getElem?_append_right (by omega), Nat.sub_self] at hm
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst m
    simp only [↓reduceIte]
    exact hz
  iapply BigSepL.bigSepL_append.2
  isplitl [H]
  · ihave H := cls_bigSepL_idx P xs ys hlen $$ H
    iapply BigSepL.bigSepL_impl $$ H
    imodintro
    iintro %i %m %hm Hi
    have hi := (List.getElem?_eq_some_iff.1 hm).1
    simp only [ite_eq_right (Nat.ne_of_lt hi)]
    iframe Hi HX
  iapply BigSepL.bigSepL_singleton.2
  simp only [Nat.zero_add, ↓reduceIte]
  iexact HX

section share
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]
variable [ρ : RemoteGS]

def shared (d : Deployment) (p : GoString) (Γ : DistView) : IProp etcdDistGF :=
  iprop(membersAt (Gg := G) (d.members.map Member.client) Γ ∗
    grpcproxy.proxyAddrAt (G := G) p Γ.kv ∗ kvNodeRegs (Gg := G) (ρ := ρ) d Γ.kv)

theorem forNode (d : Deployment) (Hd : d.WellFormed) (p : GoString) (Γ : DistView)
    (hauth : Γ.auth = false) (hp : plainEndpoint p)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hV : Nonempty (client.WEnv etcdDistGF))
    (n : Nat) (w : Workload) (i : Nat) (a : GoString)
    (hl : d.nodeList[n]? = some (w, i, a)) (hk : w.kind = W64 0) :
    shared (G := G) (ρ := ρ) d p Γ ⊢
      readproxy.nodeShare (Gg := G) (ρ := ρ) kvAll a (rotateL (d.members.map Member.client) i) p := by
  unfold shared kvNodeRegs readproxy.nodeShare
  iintro ⟨#Hm, #Hp, %γr, #Hr⟩
  iexists Γ, γr
  isplitr
  · ipureintro; exact ⟨hauth, rotateL_plain Hd i, hp, hAs, hV⟩
  isplitl []
  · iapply (membersAt_sub Γ (fun a h => mem_rotateL h)) $$ Hm
  isplitl []
  · iexact Hp
  iapply Hr $$ %n %w %i %a
  ipureintro; exact ⟨hl, hk⟩

end share
end Perennial.EtcdGrove.readlaunch
