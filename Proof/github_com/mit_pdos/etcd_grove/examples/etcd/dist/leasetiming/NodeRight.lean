/-
Lean-first (no Rocq counterpart).

# The lease right from the lease-timing nodes' invariant (#90, P3)

`notes/lease-timing-scw-proof.md`, "Phase 5". The nodes' invariant (`ltNodeShare`, `NodeInv.lean`) holds the clients'
whole KV half, so the clients' updates fire on it, as on `kvHalfInv` (`kvOpAu_of_inv`), but only those whose step
keeps the tie (`TieLemmas.lean`):

- `ltNode_kvAu`, `ltNode_kvAu1G`: a step that keeps the tie is a client update (persistent, or fired at most once and
  told anything) at no result, on the invariant;
- `kvLeaseRight_of_ltNode`: the lease right `kvLeaseRight Γ.kv` (`grantPromise.law`'s premise) from the node's share:
  every grant (`ltTie_grant`) and every lease's deposited revocation (`ltTie_revoke`; the expiry evidence it is told
  is dropped until the cache's entries are in the invariant, R2).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.TieLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

omit raftAsm in
instance ltNodeBody_timeless (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) :
    Timeless (ltNodeBody (GF := GF) γ γn Γ) := by
  unfold ltNodeBody ltBase etcdKV; infer_instance

omit raftAsm in
/-- **A step that keeps the tie is a persistent client update** at no result, on the nodes' invariant. -/
theorem ltNode_kvAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (f : KVState → KVState)
    (hf : ∀ σ st, ltTie σ st → ltTie (f σ) st) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ kvAu Γ.kv f (fun _ => iprop(True)) := by
  have Hm := ltNodeN_kvMask
  iintro #Hinv
  unfold kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑ltNodeN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb] with -
    · inext
      unfold ltNodeBody
      iexists σ, st
      iframe Hσ Hb
      ipureintro; exact Ht
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb] with -
    · inext
      unfold ltNodeBody
      iexists f σ, st
      iframe Hσ Hb
      ipureintro; exact hf σ st Ht
    imodintro
    imodintro
    itrivial

omit raftAsm in
/-- **A step that keeps the tie is a client update fired at most once**, told anything, at no result, on the nodes'
invariant (persistently). -/
theorem ltNode_kvAu1G (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (f : KVState → KVState)
    (hf : ∀ σ st, ltTie σ st → ltTie (f σ) st) (G : KVState → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ □ kvAu1G Γ.kv f G (fun _ => iprop(True)) := by
  have Hm := ltNodeN_kvMask
  iintro #Hinv
  imodintro
  unfold kvAu1G
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑ltNodeN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb] with -
    · inext
      unfold ltNodeBody
      iexists σ, st
      iframe Hσ Hb
      ipureintro; exact Ht
    imodintro
    itrivial
  · iintro ⟨Hσ, -, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb] with -
    · inext
      unfold ltNodeBody
      iexists f σ, st
      iframe Hσ Hb
      ipureintro; exact hf σ st Ht
    imodintro
    itrivial

omit raftAsm in
/-- **The lease right from the node's share** (see the file header). -/
theorem kvLeaseRight_of_ltNode (γ : LtNames) (Γ : DistView) :
    ltNodeShare (GF := GF) γ Γ ⊢ kvLeaseRight Γ.kv := by
  iintro #Hs
  iunfold ltNodeShare at Hs
  icases Hs with ⟨%γn, #Hinv⟩
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    unfold kvOpAu
    iapply ltNode_kvAu γ γn Γ _ (fun σ st h => ltTie_grant h id ttl)
    iexact Hinv
  · iintro !> - %id
    iunfold kvRevokeDep
    iexists (fun _ => iprop(True))
    iapply ltNode_kvAu1G γ γn Γ _ (fun σ st h => ltTie_revoke h id)
    iexact Hinv

end defs

end leasetiming
end EtcdGrove
end Perennial
