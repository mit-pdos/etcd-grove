/- Lean-first (no Rocq counterpart).

# The clients' half of the KV, shared from the start (#102 item 9)

`kvHalfAt γk γs` (persistent): an invariant keeps the clients' half of the KV `γk` (`etcdKV`) at its state `σ`, with

- a monotone counter at `σ`'s revision, so that any client learns that the store's later revisions are at least one it saw
  (`etcd_dist_client.healthRevUpd_of_half`), whatever the store's other clients do and whenever they start;
- half of a ghost copy of `σ`, at `γs`. The other half, `ghostVar γs ½ σ`, is the right to step the store: its holder keeps
  what it says of the store beside it, in an invariant of its own (`kvHalfInv`, which says nothing; `client.kmInv`, the
  store's history), and takes `etcdKV` out for an update (`kvHalfAt_acc`).

The namespace `kvHalfN` is outside raft's commit and the KV invariant's: a client's atomic update, at
`(⊤ \ ↑srvRaftN) \ ↑kvN`, opens it, also with an invariant of the client's own open (`kvHalfN_mask_ne`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Perennial.Ghost.MonoNat
public import Perennial.Ghost.GhostVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The namespace of the clients' half of the KV (see the file header). -/
def kvHalfN : Namespace := nroot .@ "kv_half"

theorem kvHalfN_mask : (↑kvHalfN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN :=
  Perennial.mask_ndot_ne2 nroot _ _ _ (by decide) (by decide)

theorem kvHalfN_mask_ne (x : String) (hx : "kv_half" ≠ x) :
    (↑kvHalfN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑(nroot .@ x) := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨kvHalfN_mask p hp, fun h => ndot_ne_disjoint nroot hx p ⟨hp, h⟩⟩

/-- A client's step never lowers the state's revision (it commits one revision or none). -/
theorem kvOpStep_rev_mono (op : KVOp) (σ : KVState) : σ.rev ≤ (kvOpStep op σ).rev := by
  have hc : ∀ (σ : KVState) (cs : List mvcc.Change), σ.rev ≤ (σ.commit cs).rev := by
    intro σ cs; unfold KVState.commit; split <;> simp [KVState.rev]
  cases op <;> simp only [kvOpStep] <;> (repeat' split) <;>
    (first | exact Nat.le_refl _ | exact hc _ _)

section half
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The clients' half of the KV `γk`, shared; its steps are the right of the copy at `γs`** (persistent; see the file
header). -/
def kvHalfAt (γk : KVNames) (γs : GName) : IProp GF :=
  iprop(∃ γm : GName, inv kvHalfN iprop(∃ σ : KVState, etcdKV γk σ ∗ ghostVar γs (1 : Qp).half σ ∗
    monoNatAuthOwn γm 1 σ.rev))

instance kvHalfAt_persistent (γk : KVNames) (γs : GName) : Persistent (kvHalfAt (GF := GF) γk γs) := by
  unfold kvHalfAt; infer_instance

/-- From the start's half, with the right to step the store. -/
theorem kvHalfAt_alloc (γk : KVNames) (σ : KVState) (E : CoPset) :
    etcdKV (GF := GF) γk σ ⊢ |={E}=> ∃ γs : GName, kvHalfAt γk γs ∗ ghostVar γs (1 : Qp).half σ := by
  iintro Hk
  imod (mono_nat_own_alloc (GF := GF) σ.rev) with ⟨%γm, Hm, -⟩
  imod (ghostVar_alloc (GF := GF) σ) with ⟨%γs, Hs⟩
  icases (ghostVar_split_half (GF := GF) γs 1 σ).1 $$ Hs with ⟨Hs1, Hs2⟩
  imod inv_alloc kvHalfN E iprop(∃ σ : KVState, etcdKV (GF := GF) γk σ ∗ ghostVar γs (1 : Qp).half σ ∗
    monoNatAuthOwn γm 1 σ.rev) $$ [Hk Hs1 Hm] with #Hi
  · inext
    iexists σ
    iframe Hk Hs1 Hm
  imodintro
  iexists γs
  iframe Hs2
  iunfold kvHalfAt
  iexists γm
  iexact Hi

/-- **The holder of the right takes the store's half out**, and puts it back as it was or after a client's step. -/
theorem kvHalfAt_acc (γk : KVNames) (γs : GName) (σ : KVState) (E : CoPset) (hE : (↑kvHalfN : CoPset) ⊆ E) :
    kvHalfAt (GF := GF) γk γs ∗ ghostVar γs (1 : Qp).half σ ⊢ |={E, E \ ↑kvHalfN}=> etcdKV γk σ ∗
      ((etcdKV γk σ ={E \ ↑kvHalfN, E}=∗ ghostVar γs (1 : Qp).half σ) ∧
        (∀ op : KVOp, etcdKV γk (kvOpStep op σ) ={E \ ↑kvHalfN, E}=∗ ghostVar γs (1 : Qp).half (kvOpStep op σ))) := by
  iintro ⟨#Hh, Hs⟩
  iunfold kvHalfAt at Hh
  icases Hh with ⟨%γm, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ', Hk, Hs', Hm⟩
  ihave %he := ghostVar_agree γs σ _ σ' _ $$ Hs Hs'
  subst he
  imodintro
  iframe Hk
  isplit
  · iintro Hk
    imod Hclose $$ [Hk Hs' Hm] with -
    · inext; iexists σ; iframe Hk Hs' Hm
    imodintro
    iexact Hs
  · iintro %op Hk
    imod (ghostVar_update_halves (GF := GF) (kvOpStep op σ) γs σ σ) $$ Hs Hs' with ⟨Hs, Hs'⟩
    imod (mono_nat_own_update (GF := GF) _ (kvOpStep_rev_mono op σ)) $$ Hm with ⟨Hm, -⟩
    imod Hclose $$ [Hk Hs' Hm] with -
    · inext; iexists _; iframe Hk Hs' Hm
    imodintro
    iexact Hs

end half

/-! At a machine's instance (its proofs' `imod` eliminates only its own update modality). -/

section machine
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem kvHalfAt_allocH (γk : KVNames) (σ : KVState) (E : CoPset) :
    etcdKV (GF := GF) γk σ ⊢ |={E}=> ∃ γs : GName, kvHalfAt γk γs ∗ ghostVar γs (1 : Qp).half σ :=
  kvHalfAt_alloc γk σ E

theorem kvHalfAt_accH (γk : KVNames) (γs : GName) (σ : KVState) (E : CoPset) (hE : (↑kvHalfN : CoPset) ⊆ E) :
    kvHalfAt (GF := GF) γk γs ∗ ghostVar γs (1 : Qp).half σ ⊢ |={E, E \ ↑kvHalfN}=> etcdKV γk σ ∗
      ((etcdKV γk σ ={E \ ↑kvHalfN, E}=∗ ghostVar γs (1 : Qp).half σ) ∧
        (∀ op : KVOp, etcdKV γk (kvOpStep op σ) ={E \ ↑kvHalfN, E}=∗ ghostVar γs (1 : Qp).half (kvOpStep op σ))) :=
  kvHalfAt_acc γk γs σ E hE

end machine

end EtcdGrove
end Perennial

end
