/- Lean-first. The actual restart WAL handle and its history owner (I-W, I-R). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpenR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. The migrated store supplies the abstract companion at the actual handle
and history name. The accessor uses the history owner's own mask. -/
theorem storeR_acc (h : WalH GF) (γw γs : GName) (cl : Cluster) (sd : w64 → IProp GF) (k : Nat) :
    histGsR γw γs ∗ walHistInvK h γs (walAbsPartK γw h.md) ⊢
      histGsR γw γs ∗ walHistAccK h γs (walAbsPartK γw h.md) cl sd k := by
  iintro ⟨#Hgs, #Ho⟩
  iframe Hgs
  iapply walHistInvK_acc h γs (walAbsPartK γw h.md) cl sd k (walAbPairOk_part γw h.md)
  iexact Ho

/-- I-W. Peel the accessor from the code's actual open, preserving the code
resources and fixing its area, history lower bound and store at this handle. -/
theorem walWOR_acc (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (sloc : Option GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName) (w : Loc) (p : w64 × w64) (md : Robust.WalMeta) :
    walWOR ℓ cl nid sd sloc cfg γw w p md ⊢ walWOR ℓ cl nid sd sloc cfg γw w p md ∗
      ∃ (h : WalH GF) (Hs0 : WalHist) (γs : GName),
        storeInvR h.toWalA γw cl nid sd sloc ∗ histAtR γw Hs0 ∗ histGsR γw γs ∗
        walHistShLbK γs (walRestartHist Hs0) ∗ walHistAccK h γs (walAbsPartK γw h.md) cl sd Hs0.length := by
  iintro H
  iunfold walWOR at H
  icases H with ⟨%a, %h, %σ, %id, %cid, %Hs0, %q, %he, #Hi, #Ha, #Hr, Hp, Hw, Ho, Hq,
    %γs, #Hgs, #Hlb, #Hinv, #Hlen⟩
  isplitr []
  · iunfold walWOR
    iexists a, h, σ, id, cid, Hs0, q
    iframe Hi Ha Hr Hp Hw Ho Hq
    isplitr
    · ipureintro; exact he
    iexists γs
    iframe Hgs Hlb Hinv Hlen
  · iexists h, Hs0, γs
    rw [he.1]
    iframe Hi Hr Hlb
    iapply storeR_acc h γw γs cl sd Hs0.length
    iframe Hgs Hinv

#print axioms storeR_acc
#print axioms walWOR_acc
#print axioms storeR_allocW33
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
