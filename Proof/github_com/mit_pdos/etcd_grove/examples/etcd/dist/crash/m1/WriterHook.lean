/- I-L. The post-lock hook at the server's combined writer link. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
  [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Loading the consistent index preserves both live resources. -/
theorem lkMoveK_writer (γA : ApplyNames) (γ : SrvRaft) (γw : GName) (γr : ReadNames) (k0 : Nat) (γl : GName) :
    lkMoveK γA (writerLink (srvLink (GF := GF) γ γw) γr k0 γl) iprop(True) := by
  apply lkMoveK_of_IL
  intro π s k
  simp only [writerLink]
  iintro ⟨Hs, Hi⟩
  isplitl [Hs]
  · iapply srvLink_IL_mono γ γw (π := π) s { s with k := k } rfl
      (fun _ h => h) (fun _ h => h) (fun h => h) (fun h => h) $$ Hs
  iunfold restLinkAt at Hi
  iunfold restLinkAt
  icases Hi with ⟨%e, %he, #Hmeta, Hi⟩
  iexists e
  isplitr
  · ipureintro; exact he
  isplitr; · iexact Hmeta
  iapply il_k γr k0 π.ls {s with eff := e} {s with eff := e, k := k} rfl rfl rfl $$ Hi

/-- I-L. The hook marks the write pending without moving the writer's
counter. The returned lend half rules out a return to the boot phase. -/
theorem lkStepR_writer_hook (γA : ApplyNames) (γ : SrvRaft) (γw : GName) (γr : ReadNames) (k0 : Nat) (γl : GName)
    (s : ApplyState) (i : w64) (hp : s.pending = false) :
    lendHalf (GF := GF) γw false ∗ consLk γA (writerLink (srvLink γ γw) γr k0 γl) s ⊢
      |==> (lendHalf γw false ∗ consLk γA (writerLink (srvLink γ γw) γr k0 γl)
        { s with k := i, pending := true }) := by
  iintro ⟨Hh, HL⟩
  iunfold consLk at HL
  iunfold consLk
  icases HL with (HB | ⟨#He, HI⟩)
  · iframe Hh; imodintro; ileft; iexact HB
  isimp only [writerLink] at HI
  icases HI with ⟨Hs, Hi⟩
  imod lkStepR_srvLink_hook γA γ γw s i $$ [Hh Hs] with ⟨Hh, HL⟩
  · iframe Hh; iunfold consLk; iright; iframe He Hs
  iunfold consLk at HL
  icases HL with (⟨HB, -⟩ | ⟨-, Hs⟩)
  · iunfold lendHalf at Hh
    icases Hh with ⟨%nm, #Hp, -⟩
    iexfalso
    iapply srvLink_B_pub γ γw nm $$ [$Hp $HB]
  imodintro
  iframe Hh
  iright
  isimp only [writerLink]
  iframe He Hs
  iunfold restLinkAt at Hi
  iunfold restLinkAt
  icases Hi with ⟨%e, %he, #Hmeta, Hi⟩
  iexists e
  isplitr
  · ipureintro; exact he
  isplitr; · iexact Hmeta
  iapply il_hook γr k0 γA.ph.ls {s with eff := e} {s with eff := e, k := i, pending := true} hp rfl rfl $$ Hi

end Perennial.EtcdGrove.etcd_dist.Skel
