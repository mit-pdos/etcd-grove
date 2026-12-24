/-
**A holder moved forward** (`leaseHolder`, `InvLeaseLedger.lean`): a client that read etcd's state at a revision `m`
may take its right's revision to be `m`. Lean-first (no Rocq counterpart).

The owner of a leased key needs it before a commit: what it caches may be at a later revision than its last write (an
acquisition, a delete of an absent key), and the reply's revision is after the holder's (`leaseHeld`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRight

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI Iris.ProofMode mvcc txn client

set_option linter.unusedSectionVars false

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The holder moves to a later revision the client read**, and learns that the key was quiet up to it. -/
theorem leaseHolder_advance (γ : KMNames) (ℓ : LeaseLedger) (k : GoString) (n : Nat) (m : w64) (s : List EtcdKv)
    (hn : (n : Int) ≤ sint.Z m) :
    kmInvR γ (leaseR ℓ) ∗ leaseHolder (GF := GF) ℓ k n ∗ □ (etcdModelOfKV γ).etcdState m [] s ⊢
      |={⊤}=> (leaseHolder ℓ k (sint.Z m).toNat ∗ leaseQuiet (EM := etcdModelOfKV γ) ℓ.pfx k (W64 (n : Int)) m) := by
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, Hh, #HsP⟩
  imod (leaseHolder_quiet γ ℓ k n m s hn) $$ [$Hinv $Hh] with ⟨Hh, #Hq⟩
  · rw [etcdModelOfKV_etcdState]; iexact HsP
  icases (kmEtcdState_elim γ m [] s) $$ HsP with ⟨%L, #HL, %H⟩
  icases (kmLog_lb γ L) $$ HL with ⟨%l, #Hl, %Hp⟩
  imod (kmR_acc γ (leaseR ℓ) l) $$ [$Hinv $Hl] with ⟨%c, HR, %Hc, Hclose⟩
  iunfold leaseR at HR
  icases HR with ⟨%M, Hm, %Hok⟩
  iunfold leaseHolder at Hh
  ihave %Hlk := ghost_map_lookup $$ Hm Hh
  imod (ghost_map_update (sint.Z m).toNat) $$ Hm Hh with ⟨Hm, Hh⟩
  obtain ⟨h1, h2, -, h4⟩ := Hok k n Hlk
  have hlen := (Hp.trans (log_prefix_of Hc.1)).length_le
  imod Hclose $$ [Hm] with -
  · unfold leaseR
    iexists _
    iframe Hm
    ipureintro
    intro k' n' hk'
    rcases (GMap.lookup_insert_Some M k k' (sint.Z m).toNat n').1 hk' with ⟨rfl, rfl⟩ | ⟨-, hk'⟩
    · exact ⟨h1, h2, by omega, h4.mono (by omega)⟩
    · exact Hok k' n' hk'
  imodintro
  iframe Hq
  unfold leaseHolder; iexact Hh

end Perennial.EtcdGrove.leasing
