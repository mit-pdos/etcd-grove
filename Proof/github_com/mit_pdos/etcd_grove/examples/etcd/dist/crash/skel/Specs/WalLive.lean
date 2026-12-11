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
receipt `Rcpt` (the member invariant's `snapAvailR γa`). K1's facts used here are taken as `.law` hypotheses until
`Model/Slices.lean` exports them (ruling M3); each names the K1 lemma it awaits.

Defs tier: definitions, hypotheses and lemmas over them; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Node

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params WalAbsG RS hist walOk)

/-! ## K1's WAL-side facts (taken until `Model/Slices.lean` exports them) -/

section laws
variable (P : Params)

/-- (K1, awaited in `Model/Slices.lean`: `WOk`) **I-W of a WAL state** (K1's `NodeInv.iW`, `wf`): every read-back state
of the history is committed (`walOk`), and the sync mark is within the history. -/
def WOkK (C : List P.Ent) (a : WalAbsG P.Md (RS P)) : Prop :=
  (∀ σ ∈ hist a, walOk P C σ) ∧ ∀ md H m, a = .made md H m → m ≤ H.length

/-- (K1, awaited: `WOk_mono`) I-W lifts as the cluster commits more (`walOk_mono`). -/
abbrev WOk_mono.law : Prop :=
  ∀ (C es : List P.Ent) a, WOkK P C a → WOkK P (C ++ es) a

/-- (K1, awaited: the WAL-write cases of `step_inv`) **A write keeps I-W** when every record it adds is committed:
for a relation `R` whose new history is the old one plus `new`. -/
abbrev WOk_step.law (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (new : List (RS P)) : Prop :=
  ∀ C a b, WOkK P C a → (∀ σ ∈ new, walOk P C σ) → R a b → WOkK P C b

end laws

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

theorem saveRel_hist {σ : RS P} {a b : WalAbsG P.Md (RS P)} (h : saveRel σ a b) :
    ∀ τ ∈ hist b, τ ∈ hist a ∨ τ ∈ [σ] := by
  obtain ⟨md, H, m, rfl, rfl⟩ := h
  intro τ hτ
  simp only [hist] at hτ ⊢
  simpa using hτ

theorem syncRel_hist {a b : WalAbsG P.Md (RS P)} (h : syncRel a b) :
    ∀ τ ∈ hist b, τ ∈ hist a ∨ τ ∈ ([] : List (RS P)) := by
  obtain ⟨md, H, m, rfl, rfl⟩ := h
  intro τ hτ; exact .inl hτ

theorem saveSyncRel_hist {σ : RS P} {a b : WalAbsG P.Md (RS P)} (h : saveSyncRel σ a b) :
    ∀ τ ∈ hist b, τ ∈ hist a ∨ τ ∈ [σ] := by
  obtain ⟨md, H, m, rfl, rfl⟩ := h
  intro τ hτ
  simp only [hist] at hτ ⊢
  simpa using hτ

end rels

section live
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (P : Params) (αw : WalAbs → WalAbsG P.Md (RS P)) (Clb : List P.Ent → IProp GF) (Rcpt : Nat → IProp GF)
variable [hClb : ∀ C, Persistent (Clb C)]

/-- (raft, K3: `isCommittedLogLb_agree`, `Proof/go_etcd_io/raft/v3/InvNode.lean:139`, through the entries'
abstraction) **Two committed-log lower bounds are comparable** (I-R). -/
abbrev Clb_cmp.law : Prop :=
  ∀ C1 C2, ⊢ Clb C1 -∗ Clb C2 -∗ ⌜C1 <+: C2 ∨ C2 <+: C1⌝

/-- **The receipts of a WAL state's snapshot records** (I-S, K1's `NodeInv.iS` on the WAL's side): one for every
record `j` of every read-back state (`SaveSnapshot`'s records, `wal.go:1167-1188`; `Create`'s index-0 record,
`wal.go:181`). Persistent. -/
def walRcpts (a : WalAbsG P.Md (RS P)) : IProp GF :=
  iprop(□ ∀ σ j, ⌜σ ∈ hist a ∧ j ∈ σ.recs⌝ → Rcpt j)

/-- **The live representation's body at `w`** (I-R, I-W, I-S; design §3): a committed-log lower bound with I-W at
it, the receipts, and raft's durable part `RaftD w` (K3: `rnDurBodyK`'s `StorageHoldsHF` tie, the fresh flag). -/
def walLiveBody (RaftD : WalAbs → IProp GF) (w : WalAbs) : IProp GF :=
  iprop((∃ C, Clb C ∗ ⌜WOkK P C (αw w)⌝) ∗ walRcpts P Rcpt (αw w) ∗ RaftD w)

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
`ReadAll` at the restart, after which the WAL is raft's durable state). The whole abstract state, I-W at a committed
lower bound, the receipts and raft's part allocate the invariant. -/
theorem walLive_alloc (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) (E : CoPset)
    (w : WalAbs) (C : List P.Ent) (hW : WOkK P C (αw w)) :
    ⊢ walAbsU (GF := GF) γw 1 w -∗ Clb C -∗ walRcpts P Rcpt (αw w) -∗ RaftD w ={E}=∗
      walLiveInv P αw Clb Rcpt Nw γw RaftD tok := by
  iintro Hw Hc #Hr Hd
  iunfold walLiveInv
  iapply inv_alloc Nw E
  inext; ileft; iexists w; iframe Hw; iunfold walLiveBody; iframe Hd
  isplitl [Hc]
  · iexists C; iframe Hc; ipureintro; exact hW
  · iexact Hr

/-- **The live representation serves a WAL write** (I-W, I-S, I-R; risk R1 at the raft loop's and the catch-up's
`os` steps). For a write `R` whose new history is the old one plus `new` (`hhist`), given for the added records a
committed lower bound at which they are committed (`walOk`, the caller's raft-side fact: I-W for `Save`, I-CU for the
catch-up), their receipts (I-S), and raft's own step on its durable part (`rnDurBodyK`'s `readyEnter`, K3), the
invariant gives the update the write asks for. The commit's result is `True`. Uses K1's `WOk_mono` and `WOk_step`
(awaited) and `walOk_mono` (`Model/Base.lean`). -/
theorem walLive_serves (hcmp : Clb_cmp.law Clb) (hmono : WOk_mono.law P)
    (R : WalAbsG P.Md (RS P) → WalAbsG P.Md (RS P) → Prop) (new : List (RS P))
    (hstep : WOk_step.law P R new) (hhist : ∀ a b, R a b → ∀ τ ∈ hist b, τ ∈ hist a ∨ τ ∈ new)
    (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF) (M : CoPset)
    (hN : (↑Nw : CoPset) ⊆ M) (C : List P.Ent) (hnew : ∀ σ ∈ new, walOk P C σ) :
    ⊢ walLiveInv P αw Clb Rcpt Nw γw RaftD tok -∗ Clb C -∗
      (□ ∀ σ j, ⌜σ ∈ new ∧ j ∈ σ.recs⌝ → Rcpt j) -∗
      (□ ∀ w w', ⌜R (αw w) (αw w')⌝ -∗ RaftD w ==∗ RaftD w') -∗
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
    icases Hb with ⟨⟨%C0, #Hc0, Hw0⟩, #Hr0, Hd⟩
    imod Hw0 with %hw0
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
        · iexists C0; iframe Hc0; ipureintro; exact hw0
        · iexact Hr0
      imodintro; itrivial
    · iintro %w' ⟨%hR, Hw'⟩
      imod Hmc with -
      ihave Hst := Hrs $$ %w %w'
      imod Hst $$ [] Hd with Hd
      · ipureintro; exact hR
      ihave %hpre := hcmp C0 C $$ Hc0 Hc
      -- the longer of the two bounds, with I-W and the new records lifted to it
      have hlift : ∃ C', (C' = C0 ∨ C' = C) ∧ WOkK P C' (αw w) ∧ ∀ σ ∈ new, walOk P C' σ := by
        rcases hpre with ⟨es, hes⟩ | ⟨es, hes⟩
        · refine ⟨C, .inr rfl, ?_, hnew⟩
          rw [← hes]; exact hmono C0 es _ hw0
        · refine ⟨C0, .inl rfl, hw0, fun σ hσ => ?_⟩
          rw [← hes]; exact Perennial.EtcdGrove.Skel.Model.walOk_mono es (hnew σ hσ)
      obtain ⟨C', hC', hw', hn'⟩ := hlift
      ihave #Hc' : Clb C' $$ []
      · rcases hC' with rfl | rfl
        · iexact Hc0
        · iexact Hc
      imod Hclose $$ [Hw' Hd] with -
      · inext; ileft; iexists w'; iframe Hw'; iunfold walLiveBody; iframe Hd
        isplitr
        · iexists C'; iframe Hc'; ipureintro; exact hstep C' _ _ hw' hn' hR
        · iunfold walRcpts
          iintro !> %σ %j %hσj
          obtain ⟨hσ, hj⟩ := hσj
          rcases hhist _ _ hR σ hσ with h | h
          · iunfold walRcpts at Hr0
            iapply Hr0; ipureintro; exact ⟨h, hj⟩
          · iapply Hn; ipureintro; exact ⟨h, hj⟩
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
`walAbsCrash`). The invariant, its token and the generation's `crashed` give the next state `w'`, a crash of some
state `w` the body held (`walAbsCrash`, so at rest), with I-W of `w'` at a committed lower bound, its receipts (a crash
keeps a prefix of the history), the at-rest representation `RestW w'` of the next generation and raft's crashed state
`Proto` (raft's `raftState … S ∗ nodeVacant`, `StorageHoldsHF S` of `w'`'s contents). -/
abbrev walLive_crash.spec (Nw : Namespace) (γw : GName) (RaftD : WalAbs → IProp GF) (tok : IProp GF)
    (RestW : WalAbs → IProp GF) (Proto : WalAbs → IProp GF) : Prop :=
  ⊢ walLiveInv P αw Clb Rcpt Nw γw RaftD tok -∗ tok -∗ crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (w w' : WalAbs) (C : List P.Ent), ⌜walAbsCrash w w' ∧ WOkK P C (αw w')⌝ ∗ Clb C ∗
        walRcpts P Rcpt (αw w') ∗ RestW w' ∗ Proto w'

end live

end Skel
end etcd_dist
end EtcdGrove
end Perennial
