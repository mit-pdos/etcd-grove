/-
**`handlersWG`'s protocol** (F4, design C, grpc track #81, 2026-12-04; a defs module of the serving
server's owner, internal to grpc; `notes/specs-only/ledger.md`, the entry of 2026-12-04 on the run
contracts' thread token).

grpc's run contracts give a run the handler goroutine's thread token without its top level
(`threadTokBelowTop`, `ThreadTokTop.lean`); the top level `T - 1` stays in this group's invariant for
the goroutine's whole life, backing its unit of `handlersWG`'s counter (`s = p = T - 1` at the server).

`Server.handlersWG` (`models/grpc/server.go:151`) counts the live handler goroutines: every
`serveStreams` adds `1` in its `HandleStreams` callback (`:1008`) and forks the handler goroutine,
which calls `Done` when it ends (`:1010`). Many `serveStreams` (one per connection) add concurrently
and no one holds a lock, so Perennial's leveled join (`sync.tokJoinL`, one exclusive adder,
`ownAdder`) does not fit. This is its **shared-adder** variant, for a group whose `Wait` no proof
calls (`Wait` runs only in `stop`, which has no spec: the invariant keeps the waiters at `0` for good):

* the group has a **started level** `s` and a **pending level** `p`;
* `Add(1)` (`wp_Add_of`) takes the caller's level-`p` token into the group as **pending**
  (`ownPending`); anyone who holds the persistent handle `isHWG` and a level-`p` token may add;
* at the `go` statement (`start`, `wp_fork`) the fresh thread token's level-`s` token takes the pending
  token's place, which goes back to the adder; the goroutine runs with the rest of its token and the
  right to call `Done` (`ownDone`);
* `Done` (`wp_Done_of`) gives the slot's level-`s` token back.

The counter is the `d` level-`s` tokens of the started goroutines plus the `q` level-`p` tokens of the
pending ones, so it stays below `2 * threadBound GF` (each level has fewer than `T` tokens): the premise
is `2 * threadBound GF ≤ 2 ^ 31`, which `ThreadBoundLe GF (2 ^ 30)` (`Serve`'s, F3) gives.

The specs are proved from `WaitGroup`'s, taken as hypotheses, as in `sync.tokJoinL`. A general
version belongs in Perennial (`notes/perennial-changes.md`); until then the owner keeps it here.
-/
module

public import Perennial.Proof.sync.WaitGroupTokJoinL
public import Proof.google_golang_org.grpc.ThreadTokTop

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync

namespace hwg

structure HWGNames where
  wgGn : WaitGroupNames
  /-- The started goroutines, whose slot holds their level-`s` token. -/
  depGn : GName
  /-- The goroutines added and not yet started, whose slot holds a pending level-`p` token. -/
  pendGn : GName

section protocol
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

/-- The body of the group's invariant: the counter is the `d` started goroutines (their level-`s`
tokens) and the `q` pending ones (level-`p` tokens); no waiter, ever. -/
def hwgInv (γ : HWGNames) (s p : Nat) : IProp GF :=
  iprop(∃ (ctr : w32) (d q : Nat),
    ownWaitGroup γ.wgGn ctr ∗ ownWaitGroupWaiters γ.wgGn 0 ∗
    levelToks s d ∗ ownTokAuth γ.depGn d ∗ levelToks p q ∗ ownTokAuth γ.pendGn q ∗
    ⌜sint.Z ctr = (d : Int) + q⌝)

/-- **The group's handle** (persistent): its wait group and invariant, at started level `s` and
pending level `p`. -/
def isHWG (N : Namespace) (s p : Nat) (wg : Loc) (γ : HWGNames) : IProp GF :=
  iprop(isWaitGroup wg γ.wgGn (N.@"wg") ∗ inv (N.@"inv") (hwgInv (GF := GF) γ s p) ∗
    ⌜2 * threadBound GF ≤ 2 ^ 31⌝)

instance isHWG_persistent (N : Namespace) (s p : Nat) (wg : Loc) (γ : HWGNames) :
    Persistent (isHWG (GF := GF) N s p wg γ) := by
  unfold isHWG; infer_instance

/-- **A goroutine added and not yet started**, its slot holding the adder's level-`p` token. -/
def ownPending (N : Namespace) (s p : Nat) (wg : Loc) : IProp GF :=
  iprop(∃ γ : HWGNames, ownToks γ.pendGn 1 ∗ isHWG N s p wg γ)

/-- **Permission to call `Done`**, the slot holding the goroutine's level-`s` token. -/
def ownDone (N : Namespace) (s p : Nat) (wg : Loc) : IProp GF :=
  iprop(∃ γ : HWGNames, ownToks γ.depGn 1 ∗ isHWG N s p wg γ)

/-- The group, from a zero wait group with no waiter (at the server's allocation). -/
theorem init (N : Namespace) (s p : Nat) (wg : Loc) (γwg : WaitGroupNames) (E : CoPset)
    (Hb : 2 * threadBound GF ≤ 2 ^ 31) :
    isWaitGroup (GF := GF) wg γwg (N.@"wg") ∗ ownWaitGroup γwg (W32 0) ∗
      ownWaitGroupWaiters γwg 0 ⊢ |={E}=> ∃ γ : HWGNames, isHWG N s p wg γ := by
  iintro ⟨#His, Hctr, Hwait⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γdep, Hdep⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γpend, Hpend⟩
  let γ : HWGNames := ⟨γwg, γdep, γpend⟩
  imod inv_alloc (N.@"inv") E (hwgInv (GF := GF) γ s p) $$ [Hctr Hwait Hdep Hpend] with #Hinv
  · inext
    unfold hwgInv
    iexists W32 0, 0, 0
    simp only [γ]
    iframe
    isplitr
    · iapply levelToks_zero
    isplitr
    · iapply levelToks_zero
    ipureintro
    decide
  imodintro
  iexists γ
  unfold isHWG
  iframe #
  ipureintro; exact Hb

/-- **Starting a pending goroutine**: a level-`s` token (the fresh token's, at the `go` statement)
takes the place of the pending level-`p` token, which comes back. -/
theorem start (N : Namespace) (s p : Nat) (wg : Loc) (E : CoPset) (HE : ↑(N.@"inv") ⊆ E) :
    ownPending (GF := GF) N s p wg ∗ levelTok s ⊢ |={E}=> ownDone N s p wg ∗ levelTok p := by
  iintro ⟨Hpd, Htoks⟩
  unfold ownPending
  icases Hpd with ⟨%γ, Hpend_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isHWG at Hj2
  icases Hj2 with ⟨-, #Hinv, -⟩
  imod inv_acc (E := E) HE $$ Hinv with ⟨Hi, Hclose⟩
  iunfold hwgInv at Hi
  icases Hi with ⟨%ctr, %d, %q, Hwgo, Hwait, >Hds, >Hdep, >Hqp, >Hpend, >%Hctr⟩
  icombine Hpend Hpend_tok gives %Hq1
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  icases (levelToks_add p q' 1).1 $$ Hqp with ⟨Hqp, Htokp⟩
  imod ownTokAuth_delete_S γ.pendGn q' $$ Hpend Hpend_tok with Hpend
  imod ownTokAuth_S γ.depGn d $$ Hdep with ⟨Hdep, Hdep_tok⟩
  ihave Hds := (levelToks_add s d 1).2 $$ [Hds Htoks]
  · iframe
  imod Hclose $$ [Hwgo Hwait Hds Hdep Hqp Hpend] with -
  · inext
    unfold hwgInv
    iexists ctr, d + 1, q'
    iframe
    ipureintro
    push_cast at Hctr ⊢; omega
  imodintro
  iframe Htokp
  unfold ownDone
  iexists γ
  iframe Hdep_tok Hj

/-- **The `go` statement of a pending goroutine** (`go func() { defer s.handlersWG.Done(); ... }()`):
the fresh thread token's level `s` goes into the goroutine's slot, the pending level-`p` token back to
the forking thread; the goroutine runs with the rest of the fresh token (`R`, given by `Hsplit`), the
fork's later credit and the right to call `Done`. -/
theorem wp_fork (N : Namespace) (s p : Nat) (wg : Loc) (R : IProp GF)
    (Hsplit : threadTok (GF := GF) ⊣⊢ R ∗ levelTok s) (st : Stuckness)
    (E : CoPset) (HE : ↑(N.@"inv") ⊆ E) (e : Expr) (Φ : val → IProp GF) :
    ⊢ ownPending N s p wg -∗
      ▷ (ownDone N s p wg -∗ R -∗ £ 1 -∗ WP e @ st; ⊤ {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }}) -∗
      ▷ (levelTok p -∗ Φ #()) -∗
      WP (Fork e) @ st; E {{ Φ }} := by
  iintro Hpd He HΦ
  iapply wp_fork_tok_upd
  inext
  iintro Htok Hlc
  icases Hsplit.1 $$ Htok with ⟨HR, Hs⟩
  imod start N s p wg E HE $$ [Hpd Hs] with ⟨Hd, Htokp⟩
  · iframe
  imodintro
  isplitl [He Hd HR Hlc]
  · iapply He $$ Hd HR Hlc
  · iapply HΦ $$ Htokp

/-- `handlersWG.Add(1)` by anyone holding the handle and a level-`p` token, which the new slot holds as
pending until the `go` statement. From `WaitGroup.Add`'s spec. -/
theorem WaitGroup.wp_Add_of
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (N : Namespace) (s p : Nat) (wg : Loc) (γ : HWGNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isHWG N s p wg γ ∗ levelTok p }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); ownPending N s p wg }} := by
  wp_start_folded as ⟨#Hj, Htok⟩
  ihave #Hj2 := Hj
  iunfold isHWG at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv, %Hb⟩
  wp_apply_core wp_Add wg (W64 1) γ.wgGn (N.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iunfold hwgInv at Hi
  icases Hi with ⟨%ctr, %d, %q, Hwgo, >Hwait, >Hds, >Hdep, >Hqp, >Hpend, >%Hctr⟩
  icases levelToks_add_one_lt p q $$ [Htok Hqp] with ⟨%Hqlt, Hqp⟩
  · iframe
  icases persistent_entails_left (levelToks_lt s d) $$ Hds with ⟨Hds, %Hdlt⟩
  iapply fupd_mask_intro (wg_mask_ndot_ne N "wg" "inv" (by decide))
  iintro Hmask
  inext
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have h2 : W32 (sint.Z (W64 1)) = W32 1 := by decide
  have hz : sint.Z (ctr + W32 1) = sint.Z ctr + 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwait
  iintro Hwait Hwgo
  imod Hmask with -
  imod ownTokAuth_S γ.pendGn q $$ Hpend with ⟨Hpend, Hpend_tok⟩
  imod Hclose $$ [Hwgo Hwait Hds Hdep Hqp Hpend] with -
  · inext
    unfold hwgInv
    iexists ctr + W32 (sint.Z (W64 1)), d, q + 1
    iframe
    ipureintro
    rw [h2, hz]
    push_cast; omega
  imodintro
  iapply HΦ
  unfold ownPending
  iexists γ
  iframe Hpend_tok Hj

/-- `handlersWG.Done()` by a started goroutine: the slot's level-`s` token back. From `WaitGroup.Done`'s
spec. -/
theorem WaitGroup.wp_Done_of
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (N : Namespace) (s p : Nat) (wg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ ownDone N s p wg }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); levelTok s }} := by
  wp_start_folded as Hd
  unfold ownDone
  icases Hd with ⟨%γ, Hdep_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isHWG at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv, -⟩
  wp_apply_core wp_Done wg γ.wgGn (N.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro (wg_mask_ndot_ne N "wg" "inv" (by decide))
  iintro Hmask
  inext
  iunfold hwgInv at Hi
  icases Hi with ⟨%ctr, %d, %q, Hwgo, Hwait, Hds, Hdep, Hqp, Hpend, %Hctr⟩
  icombine Hdep Hdep_tok gives %Hd1
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  icases (levelToks_add s d' 1).1 $$ Hds with ⟨Hds, Htok⟩
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; constructor <;> word
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S γ.depGn d' $$ Hdep Hdep_tok with Hdep
  imod Hclose $$ [Hwgo Hwait Hds Hdep Hqp Hpend] with -
  · inext
    unfold hwgInv
    iexists ctr - W32 1, d', q
    iframe
    ipureintro
    rw [hz]
    push_cast at Hctr ⊢; omega
  imodintro
  iapply HΦ
  iexact Htok

end protocol

end hwg

end EtcdGrove
end Perennial
