/- Lean-first (no Rocq counterpart).

# The restart's WAL history, crash-stable (#92 (C), route (ii); E OK #92 7615988469)

Between a restart's first open (`bootstrap.go:695`, `openWALFromSnapshot`) and `newRaftNode` (`:670-676`, etcd fork
`ffcd2bf6`) the WAL's history `walHistH` must be held by something a crash reaches (the crash learns the kept prefix
from it: `walRepR_born_crash`, `walHistH_crashK`), and catch-up's records (`catchUpWithBackend`, `:782-833`) must reach
it from inside the WAL ops' atomic updates, which give no `notCrashed`. So it lives in its own invariant `brHInv`, with
no crashed side (the pattern of raft's `rnDurInvK`, `InvWalCrash.lean`): the history, its synced mark `m0`, and the tie
of every prefix a crash may keep (`m0 ≤ j ≤ |Hs|`) to raft's state `S` (`wal.crashImageR`) or to the state raft's boot
law moves `S` to (`bootFixOf`). Code holds the history ghost's other half (`brHView`). Its token side `token γtk` is the
taken state: whoever holds the token (the slot's arm (ii), `compArmII`) takes the body out by swapping the token in
(`newRaftNode`'s lend; the boot-fix move, which re-allocates at the moved state). Ledger 2026-12-11 "#92 (C) brSlotAcc".

Defs tier: definitions and lemmas, no proof of a Go function.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The restart history's invariant namespace (disjoint from the slot's, the store's, raft's and the member's: a name
of its own under `nroot`). -/
abbrev brHN : Namespace := nroot .@ "etcdBrHist"

theorem brHN_disj_srvCluster : (↑brHN : CoPset) ## ↑srvClusterN := by
  intro p ⟨h1, h2⟩
  exact ndot_ne_disjoint nroot (by decide : "etcdBrHist" ≠ "raft_commit") p ⟨h1, srvClusterN_sub p h2⟩

section brst
variable [GooseExts]

/-- (#92 (C), E OK 7615988469 Q2) **Arm (ii)'s WAL stage**, a ghost of its own (half in the slot's arm (ii), half with
code): `.closed`, the WAL not opened yet (the boot's read history tied); `.opened γH`, open, its history in `brHInv`
with code's view at `γH`; `.shut Hs`, catch-up's case (B) Close-to-reopen window (`bootstrap.go:812-817`) at the
closed history `Hs`. The handle is not recorded (`WalH` is not countable; the store's `walHdlS` pins it). -/
inductive BrSt | closed | opened (γH : GName) | shut (Hs : WalHist)

instance BrSt.countable : Pos.Countable BrSt :=
  .ofInjective (fun
      | .closed => Pos.Countable.encode (none : Option (GName ⊕ WalHist))
      | .opened γH => Pos.Countable.encode (some (Sum.inl γH : GName ⊕ WalHist))
      | .shut Hs => Pos.Countable.encode (some (Sum.inr Hs : GName ⊕ WalHist)))
    (by
      rintro (_ | a | a) (_ | b | b) h <;> have h := Pos.encode_inj h <;> simp only [Option.some.injEq,
        reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
      · rfl
      · rw [h]
      · rw [h])

end brst

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The WAL's crash image is persistent. -/
instance wal_crashImageR_persistent (cl : Cluster) (S : RaftState) (σ : StorContents) :
    Persistent (wal.crashImageR (GF := GF) cl S σ) := by
  unfold wal.crashImageR; infer_instance

/-- The WAL's crash image is timeless (its parts: pure facts, the snapshot certificate, a committed-log bound). -/
instance wal_crashImageR_timeless (cl : Cluster) (S : RaftState) (σ : StorContents) :
    Timeless (wal.crashImageR (GF := GF) cl S σ) := by
  unfold wal.crashImageR walSnapCert; infer_instance

/-- **Code's half of the restart history's ghost**: the history `Hs` and its synced mark `m0`. -/
def brHView (γH : GName) (Hs : WalHist) (m0 : Nat) : IProp GF :=
  ghostVar γH (1 : Qp).half (Hs, m0)

instance brHView_timeless (γH : GName) (Hs : WalHist) (m0 : Nat) : Timeless (brHView (GF := GF) γH Hs m0) := by
  unfold brHView; infer_instance

/-- **The restart history's body** at raft's state `S` and the open WAL `h`: the history `Hs` (`walHistH`, sized), the
ghost's other half, the synced mark `m0` (within `Hs`, with the prefixes' crash facts from it on, `walOkFrom`), and the
tie at every prefix a crash may keep (`compArmII`'s, before #92 (C) held by the arm itself). -/
def brHBody (cl : Cluster) (S : RaftState) (h : WalH GF) (γH : GName) : IProp GF :=
  iprop(∃ (Hs : WalHist) (m0 : Nat), walHistH h Hs true ∗ brHView γH Hs m0 ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m0) ∗
    ⌜m0 ≤ Hs.length ∧ Perennial.EtcdGrove.Robust.walOkFrom m0 Hs⌝ ∗
    (∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ Hs.length⌝ -∗ ∃ σ0 : StorContents, ⌜walRead (Hs.take j) = some σ0⌝ ∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0)))

/-- **The restart history's invariant** (no crashed side): the body, or taken (the token `γtk`, and both remaining
halves of the history ghost: whoever takes the body holds code's view and leaves both, so code's half refutes this
side, K1, E OK #92 7616850091). -/
def brHInv (cl : Cluster) (S : RaftState) (h : WalH GF) (γH γtk : GName) : IProp GF :=
  inv brHN iprop(brHBody cl S h γH ∨
    (token γtk ∗ ∃ (Hs Hs' : WalHist) (m0 m0' : Nat), brHView γH Hs m0 ∗ brHView γH Hs' m0'))

instance brHInv_persistent (cl : Cluster) (S : RaftState) (h : WalH GF) (γH γtk : GName) :
    Persistent (brHInv (GF := GF) cl S h γH γtk) := by
  unfold brHInv; infer_instance

/-- The two halves agree. -/
theorem brHView_agree (γH : GName) (Hs Hs' : WalHist) (m0 m0' : Nat) :
    brHView (GF := GF) γH Hs m0 ∗ brHView γH Hs' m0' ⊢ ⌜Hs = Hs' ∧ m0 = m0'⌝ := by
  unfold brHView
  iintro ⟨H1, H2⟩
  icases ghostVar_agree γH _ _ _ _ $$ H1 H2 with %e
  ipureintro
  exact Prod.mk.inj e

/-- The two halves agree, both kept. -/
theorem brHView_agreeK (γH : GName) (Hs Hs' : WalHist) (m0 m0' : Nat) :
    brHView (GF := GF) γH Hs m0 ∗ brHView γH Hs' m0' ⊢
      ⌜Hs = Hs' ∧ m0 = m0'⌝ ∗ (brHView γH Hs m0 ∗ brHView γH Hs' m0') :=
  persistent_entails_right (brHView_agree γH Hs Hs' m0 m0')

/-- Three halves cannot exist (code's view refutes `brHInv`'s taken side). -/
theorem brHView_three (γH : GName) (Hs1 Hs2 Hs3 : WalHist) (m1 m2 m3 : Nat) :
    brHView (GF := GF) γH Hs1 m1 ∗ brHView γH Hs2 m2 ∗ brHView γH Hs3 m3 ⊢ False := by
  unfold brHView
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %H12
  obtain ⟨-, e⟩ := H12
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  ihave Hfull := (ghostVar_split_half γH 1 _).2 $$ [H1 H2]
  · iframe
  icombine Hfull H3 gives %Hv
  exfalso
  exact Qp_one_add_not_le _ Hv.1

/-- Both halves move together. -/
theorem brHView_update (γH : GName) (Hs Hs' Hn : WalHist) (m0 m0' mn : Nat) :
    ⊢ brHView (GF := GF) γH Hs m0 -∗ brHView γH Hs' m0' ==∗ brHView γH Hn mn ∗ brHView γH Hn mn := by
  unfold brHView
  iintro H1 H2
  iapply ghostVar_update_halves (Hn, mn) γH (Hs, m0) (Hs', m0') $$ H1 H2

/-- A fresh ghost, both halves at `(Hs, m0)`. -/
theorem brHView_alloc (Hs : WalHist) (m0 : Nat) :
    ⊢ |==> ∃ γH : GName, brHView (GF := GF) γH Hs m0 ∗ brHView γH Hs m0 := by
  unfold brHView
  iintro
  imod ghostVar_alloc (GF := GF) (Hs, m0) with ⟨%γH, H⟩
  icases (ghostVar_split_half (GF := GF) γH (1 : Qp) (Hs, m0)).1 $$ H with ⟨H1, H2⟩
  imodintro
  iexists γH
  iframe H1 H2

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial
