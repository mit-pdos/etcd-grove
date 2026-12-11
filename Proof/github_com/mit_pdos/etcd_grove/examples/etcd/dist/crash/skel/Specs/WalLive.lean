/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): the WAL's live representation and its run-time operations as updates it
serves** (design §3 "the live representation"; I-R, I-W, I-S, I-CU). From `Open`'s return (restart,
`bootstrap.go:847-890`) or `Create`'s (first start) the WAL's whole abstract state `walAbsU γw 1 w` sits in one
invariant, `walLiveInv`, with:
- a committed-log lower bound `Clb C` and K1's `WOk C (αw w)` (I-W: every read-back state of the history is
  committed, `walOk`);
- a receipt `Rcpt j` for every snapshot record `j` of every read-back state (I-S, K1's `NodeInv.iS` restricted to the
  WAL's side: the member invariant turns a receipt into `dbOK`);
- raft's durable part `RaftD w` (I-R: raft's `rnDurBodyK` tie of `raftState` to the WAL's contents; K3).

Every write of the WAL (`Save`, `SaveSnapshot`, `SaveSnap`, `Sync`, the catch-up's writes, `RecordSnapshotDrop`) is an
update `walStepAU` of `walAbsU γw 1` along a relation `R` on K1's abstract WAL states, opened with the generation's
`notCrashed` (`Proof/os/SharedAuX.lean`); `walLive_serves` serves it given, for the records it adds, their `walOk`
(I-W/I-CU, the caller's raft-side fact) and their receipts (I-S), and raft's own step on `RaftD`.

Generic in K1's `Params P`, the abstraction `αw` of the real WAL state into K1's (`rsOf`, K3; hSC ruling M1), the
committed-log lower bound `Clb` (raft's `isCommittedLogLb` through the entries' abstraction, K3; ruling M2) and the
receipt `Rcpt` (the member invariant's `snapAvailR γa`). K1's facts are `Model/Slices.lean`'s (`WOk`, `WOk_write`,
`WOk_sync`, `WOk_prefix`, `WOk_sup`), cited at each use.

Defs tier: definitions, hypotheses and lemmas over them; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params WalAbsG RS walOk WOk WOk_write WOk_sync WOk_prefix WOk_sup)

/-! ## The writes' relations on K1's WAL states, and their I-W slices -/

section rels
variable {P : Params}

/-- **`Save`/`SaveSnapshot`/`SaveSnap`'s write** (I-W: `wal.go:1539-1588`; K1's `saveReady`, `saveSnapOwn`,
`saveSnapRecv`): the history grows by the read-back state `σ`, unsynced. -/
def saveRel (σ : RS P) (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md (H ++ [σ]) m

/-- **`Sync`** (`wal.go:1521-1533`, `raft.go:284-297`; K1's `walSync`): the sync mark moves to the end. -/
def syncRel (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md H H.length

/-- **The restart's synced write** (I-CU: `catchUpWithBackend`'s `SaveSnapshot(ci)` + `Save(st)` + `Sync`,
`bootstrap.go:751-842`, and `RecordSnapshotDrop`, `:880`; K1's `bootWalWrite`): the history grows by `σ`, synced. -/
def saveSyncRel (σ : RS P) (a b : WalAbsG P.Md (RS P)) : Prop :=
  ∃ md H m, a = .made md H m ∧ b = .made md (H ++ [σ]) (H.length + 1)

/-- **What the live representation needs of a write `R` adding the records `new`** (I-W): it keeps `WOk` when the
added read-back states are committed and their snapshot records are in the record set, and it stays a created WAL. -/
structure WriteOk (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (new : List (RS P)) : Prop where
  wok : ∀ C a b A, WOk C a A → (∀ σ ∈ new, walOk P C σ ∧ ∀ j ∈ σ.recs, j ∈ A) → R a b → WOk C b A
  made : ∀ a b, R a b → b ≠ .none

/-- `Save`'s write is one (K1's `WOk_write`, `m' := m`). -/
theorem saveRel_ok (σ : RS P) : WriteOk (saveRel σ) [σ] where
  wok := by
    rintro C a b A hW hn ⟨md, H, m, rfl, rfl⟩
    have := hn σ (by simp)
    exact WOk_write hW this.1 this.2 (by have := hW.1 md H m rfl; omega)
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

/-- The catch-up's synced write is one (K1's `WOk_write`, `m' := |H| + 1`). -/
theorem saveSyncRel_ok (σ : RS P) : WriteOk (saveSyncRel σ) [σ] where
  wok := by
    rintro C a b A hW hn ⟨md, H, m, rfl, rfl⟩
    have := hn σ (by simp)
    exact WOk_write hW this.1 this.2 (Nat.le_refl _)
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

/-- `Sync` is one (K1's `WOk_sync`). -/
theorem syncRel_ok : WriteOk (P := P) syncRel [] where
  wok := by
    rintro C a b A hW - ⟨md, H, m, rfl, rfl⟩
    exact WOk_sync hW
  made := by rintro a b ⟨md, H, m, -, rfl⟩ h; cases h

end rels

section live
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (P : Params) (αw : WalAbs → WalAbsG P.Md (RS P)) (Clb : List P.Ent → IProp GF) (Rcpt : Nat → IProp GF)
variable [hClb : ∀ C, Persistent (Clb C)] [hRcpt : ∀ j, Persistent (Rcpt j)]
variable [hClbT : ∀ C, Timeless (Clb C)] [hRcptT : ∀ j, Timeless (Rcpt j)]

/-- (raft, K3: `isCommittedLogLb_agree`, `Proof/go_etcd_io/raft/v3/InvNode.lean:139`, through the entries'
abstraction; the pure side is K1's `committed_comparable`) **Two committed-log lower bounds are comparable** (I-R). -/
abbrev Clb_cmp.law : Prop :=
  ∀ C1 C2, ⊢ Clb C1 -∗ Clb C2 -∗ ⌜C1 <+: C2 ∨ C2 <+: C1⌝

/-- **A record set's receipts** (I-S): one persistent receipt per index (the member invariant's `snapAvailR γa`). -/
def rcpts (A : List Nat) : IProp GF := iprop(□ ∀ j, ⌜j ∈ A⌝ → Rcpt j)

instance rcpts_persistent (A : List Nat) : Persistent (rcpts Rcpt A) := by
  unfold rcpts; infer_instance

instance rcpts_timeless (A : List Nat) : Timeless (rcpts Rcpt A) := by
  unfold rcpts; infer_instance

/-- **The live representation's body at `w`** (I-R, I-W, I-S; design §3): a created WAL (the handover happens at or
after `Create`); K1's WAL slice `WOk C (αw w) A` at a committed lower bound `C` and a record set `A` (`NodeInv`'s `wf`,
`iW`, and the records of `iS`); a receipt for every index of `A` (the member invariant turns it into `dbOK`, I-S); and
raft's durable part `RaftD w` (K3: `rnDurBodyK`'s `StorageHoldsHF` tie and its fresh flag). -/
def walLiveBody (RaftD : WalAbs → IProp GF) (w : WalAbs) : IProp GF :=
  iprop(⌜αw w ≠ .none⌝ ∗ (∃ C A, Clb C ∗ ⌜WOk C (αw w) A⌝ ∗ rcpts Rcpt A) ∗ RaftD w)

/-- **The WAL's live representation** (design §3; I-R/I-W/I-S): the whole of `walAbsU γw`, the body, or the crash's
token. Allocated at `Open`'s return on a restart (`walLive_alloc`), at `Create`'s on a first start. -/
def walLiveInv (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) : IProp GF :=
  inv Nw iprop((∃ w : WalAbs, walAbsU γw 1 w ∗ walLiveBody P αw Clb Rcpt RaftD w) ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ tok)

instance walLiveInv_persistent (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) :
    Persistent (walLiveInv P αw Clb Rcpt Nw γw RaftD tok) := by
  unfold walLiveInv; infer_instance

/-- **A WAL write's update** (`osAUncX` over the whole abstract state; the commit returns the new real state `w'`,
related by `R` on K1's states). -/
def walStepAU (γw : GName) (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop)
    (Q : WalAbs → WalAbs → IProp GF) (M : CoPset) : IProp GF :=
  Fs.osAUncX (L := hG.goose_localGS) (fun w : WalAbs => walAbsU (GF := GF) γw 1 w)
    (fun w (w' : WalAbs) => iprop(⌜R (αw w) (αw w')⌝ ∗ walAbsU (GF := GF) γw 1 w')) Q M

/-- **The live representation's allocation: `Open`'s handover** (design §3; `bootstrap.go:847-890`: `wal.Open` and
`ReadAll` at the restart, after which the WAL is raft's durable state). -/
theorem walLive_alloc (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) (E : CoPset)
    (w : WalAbs) (C : List P.Ent) (A : List Nat) (hne : αw w ≠ .none) (hW : WOk C (αw w) A) :
    ⊢ walAbsU (GF := GF) γw 1 w -∗ Clb C -∗ rcpts Rcpt A -∗ RaftD w ={E}=∗
      walLiveInv P αw Clb Rcpt Nw γw RaftD tok := by
  iintro Hw #Hc #Hr Hd
  iunfold walLiveInv
  iapply inv_alloc Nw E
  inext; ileft; iexists w; iframe Hw; iunfold walLiveBody; iframe Hd
  isplitr
  · ipureintro; exact hne
  iexists C, A; iframe Hc Hr; ipureintro; exact hW

/-- **The live representation serves a WAL write** (I-W, I-S, I-R; risk R1 at the raft loop's and the catch-up's
`os` steps). For a write `R` adding the read-back states `new` (`WriteOk`), given a committed lower bound at which they
are committed (`walOk`: the caller's raft-side fact, I-W for `Save`, I-CU for the catch-up), the receipts of their
snapshot records (I-S) and raft's own step on its durable part (`rnDurBodyK`'s `readyEnter`, K3), the invariant gives
the update the write asks for. The commit's result is `True`. Uses K1's `WOk_prefix`, `WOk_sup`, `walOk_prefix` and,
through `WriteOk`, `WOk_write`/`WOk_sync`. -/
theorem walLive_serves (hcmp : Clb_cmp.law P Clb)
    (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (new : List (RS P)) (hR : WriteOk R new)
    (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) (M : CoPset)
    (hN : (↑Nw : CoPset) ⊆ M) (C : List P.Ent) (An : List Nat) (hnew : ∀ σ ∈ new, walOk P C σ)
    (hAn : ∀ σ ∈ new, ∀ j ∈ σ.recs, j ∈ An) :
    ⊢ walLiveInv P αw Clb Rcpt Nw γw RaftD tok -∗ Clb C -∗ rcpts Rcpt An -∗
      (□ ∀ w w', ⌜R (αw w) (αw w')⌝ -∗ ▷ RaftD w ={∅}=∗ ▷ RaftD w') -∗
      walStepAU P αw γw R (fun _ _ => iprop(True)) M := by
  iintro #Hinv #Hc #Hn #Hrs
  unfold walStepAU
  iapply Fs.osAUncX_coiter (L := hG.goose_localGS) _ _ _ iprop(True) M $$ [] []
  · iintro !> -
    unfold Fs.osAUncXPre
    iintro Hnc
    iunfold walLiveInv at Hinv
    imod inv_acc hN $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with (⟨%w, Hw, Hb⟩ | ⟨Hcr, -⟩)
    rotate_left
    · imod Hcr
      iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    imod Hw
    iunfold walLiveBody at Hb
    icases Hb with ⟨Hne, ⟨%C0, %A0, Hc0, Hw0, Hr0⟩, Hd⟩
    imod Hne with %hne
    imod Hw0 with %hw0
    imod Hc0 with #Hc0
    imod Hr0 with #Hr0
    imod (fupd_mask_subseteq (E1 := M \ ↑Nw) (E2 := ∅) Std.LawfulSet.empty_subset) with Hmc
    imodintro
    iexists w
    iframe Hw Hnc
    isplit
    · iintro Hw
      imod Hmc with -
      imod Hclose $$ [Hw Hd] with -
      · inext; ileft; iexists w; iframe Hw; iunfold walLiveBody; iframe Hd
        isplitr
        · ipureintro; exact hne
        iexists C0, A0; iframe Hc0 Hr0; ipureintro; exact hw0
      imodintro; itrivial
    · iintro %w' ⟨%hRw, Hw'⟩
      ihave Hst := Hrs $$ %w %w'
      imod Hst $$ [] Hd with Hd
      · ipureintro; exact hRw
      imod Hmc with -
      ihave %hpre := hcmp C0 C $$ Hc0 Hc
      -- the longer of the two bounds, the record sets joined
      have hlift : ∃ C', (C' = C0 ∨ C' = C) ∧ WOk C' (αw w) (A0 ++ An) ∧
          ∀ σ ∈ new, walOk P C' σ ∧ ∀ j ∈ σ.recs, j ∈ A0 ++ An := by
        have hsup : WOk C0 (αw w) (A0 ++ An) := WOk_sup (fun j hj => List.mem_append_left _ hj) hw0
        have hrec : ∀ σ ∈ new, ∀ j ∈ σ.recs, j ∈ A0 ++ An := fun σ hσ j hj =>
          List.mem_append_right _ (hAn σ hσ j hj)
        rcases hpre with h | h
        · exact ⟨C, .inr rfl, WOk_prefix h hsup, fun σ hσ => ⟨hnew σ hσ, hrec σ hσ⟩⟩
        · exact ⟨C0, .inl rfl, hsup, fun σ hσ =>
            ⟨Perennial.EtcdGrove.Skel.Model.walOk_prefix h (hnew σ hσ), hrec σ hσ⟩⟩
      obtain ⟨C', hC', hw', hn'⟩ := hlift
      ihave #Hc' : Clb C' $$ []
      · rcases hC' with rfl | rfl
        · iexact Hc0
        · iexact Hc
      imod Hclose $$ [Hw' Hd] with -
      · inext; ileft; iexists w'; iframe Hw'; iunfold walLiveBody; iframe Hd
        isplitr
        · ipureintro; exact hR.made _ _ hRw
        iexists C', A0 ++ An; iframe Hc'
        isplitr
        · ipureintro; exact hR.wok C' _ _ _ hw' hn' hRw
        iunfold rcpts
        iintro !> %j %hj
        rcases List.mem_append.mp hj with h | h
        · iunfold rcpts at Hr0; iapply Hr0; ipureintro; exact h
        · iunfold rcpts at Hn; iapply Hn; ipureintro; exact h
      imodintro; itrivial
  · itrivial

/-! ## The operations (K3 hypotheses, at the ghost level)

Each WAL write, from the code's handle `Hh` (the open WAL's points-to and lock, K3), at a step where the generation has
not crashed, commits the client's `walStepAU` at its relation. K3 states each as the Go call's triple with the call's
`WP` in place of the fancy update (as `Specs/RsComp.lean`'s `dataOp.spec`). -/

/-- **A WAL write's spec shape** (ghost level). -/
abbrev walOp.spec (γw : GName) (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (Hh : IProp GF) : Prop :=
  ∀ (Q : WalAbs → WalAbs → IProp GF) (M : CoPset),
    ⊢ Hh -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ walStepAU P αw γw R Q M -∗
      |={M}=> Hh ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ w w', Q w w'

/-- **The raft loop's `Save(st, ents)`** (`raft.go:264`, `storage.Save` → `wal.Save`, `wal.go:1539-1588`; I-W): the
history grows by `σ` (K1's `saveReady`). -/
abbrev walSave.spec (γw : GName) (σ : RS P) (Hh : IProp GF) : Prop := walOp.spec P αw γw (saveRel σ) Hh

/-- **The raft loop's `SaveSnap(snap)`** (`raft.go:257`, `storage.SaveSnap` → `wal.SaveSnapshot`, `wal.go:1167-1188`;
I-S): the history grows by `σ`, whose records add the snapshot's index `j` (K1's `saveSnapRecv`/`saveSnapOwn`). Its
caller serves it with the receipt of `j` (`walLive_serves`): rafthttp's `SaveDBFrom` minted it for a received
snapshot; the own snapshot mints it after `KV().Commit()` (`server.go:2134-2160`), every backend held then at least `j`. -/
abbrev walSaveSnap.spec (γw : GName) (σ : RS P) (Hh : IProp GF) : Prop := walOp.spec P αw γw (saveRel σ) Hh

/-- **`Sync`** (`raft.go:284-297`, `wal.Sync`; and `Save`'s own `MustSync` sync; I-W): K1's `walSync`. -/
abbrev walSync.spec (γw : GName) (Hh : IProp GF) : Prop := walOp.spec P αw γw syncRel Hh

/-- **The catch-up's write at the restart** (I-CU: `catchUpWithBackend`, `bootstrap.go:751-842`: `SaveSnapshot(ci)`,
`Save(st)`, `Sync`; and `RecordSnapshotDrop`, `:880`), as one synced write of `σ` (K1's `bootWalWrite`). Its records
are the old ones or at most the opened backend's `ci`: the caller mints their receipts from the member invariant. -/
abbrev walCatchUp.spec (γw : GName) (σ : RS P) (Hh : IProp GF) : Prop := walOp.spec P αw γw (saveSyncRel σ) Hh

/-- **The live representation's crash law** (K3; I-R, I-W, I-S; design §3 "crash law": `rnDurK_crash` into
`walAbsCrash`). The invariant, its token and the generation's `crashed` give a state `w` the body held (created, its
slice `WOk C (αw w) A` with `A`'s receipts) and its crash `w'` (`walAbsCrashG` on K1's states, `αw` commuting with the
crash: K3), the at-rest representation `RestW w'` of the next generation and raft's crashed state `Proto w'` (raft's
`raftState … S ∗ nodeVacant`, `StorageHoldsHF S` of `w'`'s contents). -/
abbrev walLive_crash.spec (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF)
    (RestW : WalAbs → IProp GF) (Proto : WalAbs → IProp GF) : Prop :=
  ⊢ walLiveInv P αw Clb Rcpt Nw γw RaftD tok -∗ tok -∗ crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (w w' : WalAbs) (C : List P.Ent) (A : List Nat),
        ⌜αw w ≠ .none ∧ WOk C (αw w) A ∧ Perennial.EtcdGrove.Skel.Model.walAbsCrashG (αw w) (αw w')⌝ ∗ Clb C ∗ rcpts Rcpt A ∗
        RestW w' ∗ Proto w'

end live

end Skel
end etcd_dist
end EtcdGrove
end Perennial
