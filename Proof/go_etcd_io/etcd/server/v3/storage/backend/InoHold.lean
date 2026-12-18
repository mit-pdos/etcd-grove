/-
**The opener's takeable quarter of a crash-mode backend's current file** (#92 landing 2b-2, phase 1;
`notes/defrag-proof/plan.md`, "Landing 2b-2"; ledger 2026-12-18, "landing 2b-2: the takeable quarter").

In landing 2b-1 the opener's quarter of `inoCur` (Amendment 3 (d)) is parked for the backend's whole life in
`tagIno γd (some i0) := inv inoMN (inoCur γd ¼ i0)`, so that whoever holds the tag learns that the current file is
the opened file `i0` (`tagIno_agree`). The crash swap (Amendment 3 (b), (c)) moves `inoCur` whole, so the parked
quarter must be takeable. Here it is parked against an exchange token `gq` that the opener allocates and keeps:

- `inoPark γv i0 gq := inv inoMN (inoCur γv ¼ i0 ∨ token gq)`: the quarter parked at `i0`, or (once taken) the token;
- `inoHold γv i0 gq i := inoPark γv i0 gq ∗ ((token gq ∗ ⌜i = i0⌝) ∨ inoCur γv ¼ i)`: the opener's share, exclusive:
  the token (the quarter still parked, at `i0`), or the quarter itself, at `i`.

Laws: the holder agrees with any other share of the current file (`inoHold_agree`; with the token alone,
`inoPark_agree`, the form the record's crash law needs before `New` returns); the holder can take the quarter
(`inoHold_take`) and give it back at any file (`inoHold_of_cur`); and the swap, holding the other three quarters (code's
`bPathQ` ¼, `dbRestF`'s ¼, the commit invariant's crash case's ¼) and the holder's lent share, moves the current file
to the renamed one and gives back the holder's share there (`inoHold_swap`). After a first swap the token stays in the
parked invariant, so no token holder exists any more and every share is a plain fraction of `inoCur`, which agree.

Standalone: nothing imports this module yet (phase 2 replaces `tagIno` with it). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section inohold
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The opener's quarter of the current file, parked at the opened file `i0` against the token `gq`**
(persistent): the quarter, or, once the token's holder took it, the token. -/
def inoPark (γv : VDB) (i0 : Fs.Ino) (gq : GName) : IProp GF :=
  iprop(inv inoMN iprop(inoCur γv (1 : Qp).half.half i0 ∨ token gq))

instance inoPark_persistent (γv : VDB) (i0 : Fs.Ino) (gq : GName) :
    Persistent (inoPark (GF := GF) γv i0 gq) := by
  unfold inoPark; infer_instance

/-- **The opener's share of the current file, at `i`**: the parked quarter's invariant, and the token (the quarter
still parked, so `i` is the opened file `i0`) or the quarter itself. -/
def inoHold (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) : IProp GF :=
  iprop(inoPark γv i0 gq ∗ ((token gq ∗ ⌜i = i0⌝) ∨ inoCur γv (1 : Qp).half.half i))

/-- **Parking**: `New`, after `vdb_alloc`, parks the opener's quarter at the opened file, against the token name the
opener chose (the opener keeps the token). -/
theorem inoPark_alloc (γv : VDB) (i0 : Fs.Ino) (gq : GName) (E : CoPset) :
    inoCur (GF := GF) γv (1 : Qp).half.half i0 ⊢ |={E}=> inoPark γv i0 gq := by
  unfold inoPark
  iintro H
  imod (inv_alloc inoMN E iprop(inoCur γv (1 : Qp).half.half i0 ∨ token gq)) $$ [H] with #Hinv
  · inext; ileft; iexact H
  imodintro
  iexact Hinv

/-- The opener's share at the opened file, from the parked quarter and the token. -/
theorem inoHold_init (γv : VDB) (i0 : Fs.Ino) (gq : GName) :
    inoPark (GF := GF) γv i0 gq ∗ token gq ⊢ inoHold γv i0 gq i0 := by
  unfold inoHold
  iintro ⟨#Hp, Ht⟩
  iframe Hp
  ileft
  iframe Ht
  ipureintro; rfl

/-- The opener's share from a quarter of the current file (after a take, or the swap). -/
theorem inoHold_of_cur (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) :
    inoPark (GF := GF) γv i0 gq ∗ inoCur γv (1 : Qp).half.half i ⊢ inoHold γv i0 gq i := by
  unfold inoHold
  iintro ⟨#Hp, Hi⟩
  iframe Hp
  iright
  iexact Hi

/-- **The token agrees** (the record's crash law before `New` returns: the opener holds only the token): with the
token, the parked quarter is still in the invariant, so any share of the current file is at `i0`. -/
theorem inoPark_agree (γv : VDB) (i0 : Fs.Ino) (gq : GName) (q : Qp) (i : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoPark (GF := GF) γv i0 gq ∗ token gq ∗ inoCur γv q i ⊢ |={E}=> token gq ∗ inoCur γv q i ∗ ⌜i = i0⌝ := by
  unfold inoPark
  iintro ⟨#Hinv, Ht, Hi⟩
  iinv Hinv with Hb Hclose
  icases Hb with >(Hb | Ht')
  · icases inoCur_agree' γv _ _ i i0 $$ [$Hi $Hb] with ⟨Hi, Hb, %h⟩
    imod Hclose $$ [Hb] with -
    · inext; ileft; iexact Hb
    imodintro
    iframe Ht Hi
    ipureintro; exact h
  · iexfalso
    iapply token_exclusive gq $$ Ht Ht'

/-- **The holder agrees**: any other share of the current file is at the holder's file. -/
theorem inoHold_agree (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) (q : Qp) (j : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ∗ inoCur γv q j ⊢ |={E}=> inoHold γv i0 gq i ∗ inoCur γv q j ∗ ⌜j = i⌝ := by
  unfold inoHold
  iintro ⟨⟨#Hp, Hh⟩, Hj⟩
  icases Hh with (⟨Ht, %hi⟩ | Hi)
  · subst hi
    imod inoPark_agree γv i gq q j E hE $$ [$Hp $Ht $Hj] with ⟨Ht, Hj, %h⟩
    imodintro
    iframe Hp Hj
    isplitl [Ht]
    · ileft; iframe Ht; ipureintro; rfl
    · ipureintro; exact h
  · icases inoCur_agree' γv _ _ i j $$ [$Hi $Hj] with ⟨Hi, Hj, %h⟩
    imodintro
    iframe Hp Hj
    isplitl [Hi]
    · iright; iexact Hi
    · ipureintro; exact h.symm

/-- **The take**: the holder's quarter, out of the parked invariant if it is still there (the token goes in its
place). `inoHold_of_cur` gives the share back, at whatever file the quarter is then. -/
theorem inoHold_take (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ⊢ |={E}=> inoPark γv i0 gq ∗ inoCur γv (1 : Qp).half.half i := by
  unfold inoHold
  iintro ⟨#Hp, Hh⟩
  icases Hh with (⟨Ht, %hi⟩ | Hi)
  · subst hi
    iunfold inoPark at Hp
    iinv Hp with Hb Hclose
    icases Hb with >(Hb | Ht')
    · imod Hclose $$ [Ht] with -
      · inext; iright; iexact Ht
      imodintro
      iframe Hb
      iunfold inoPark
      iexact Hp
    · iexfalso
      iapply token_exclusive gq $$ Ht Ht'
  · imodintro
    iframe Hp Hi

/-- **The swap's exchange** (Amendment 3 (b), (c): `finishDefrag`'s crash path at the rename's commit point, holding
the batch lock (`dbRestF`'s quarter), `b.mu`'s writer side and the commit invariant (its crash case's quarter), code's
`bPathQ` quarter, and the opener's share lent through the caller's hook): the four quarters agree (the old file is
the holder's `i`), the current file moves to the renamed file `i1`, and each piece goes back at `i1`, the holder's
share included. Any other share of `inoCur` is one of these four, so agreement holds for every holder after the
swap as before. -/
theorem inoHold_swap (γv : VDB) (i0 : Fs.Ino) (gq : GName) (i a b c i1 : Fs.Ino) (E : CoPset)
    (hE : (↑inoMN : CoPset) ⊆ E) :
    inoHold (GF := GF) γv i0 gq i ∗ inoCur γv (1 : Qp).half.half a ∗ inoCur γv (1 : Qp).half.half b ∗
        inoCur γv (1 : Qp).half.half c ⊢
      |={E}=> ⌜a = i ∧ b = i ∧ c = i⌝ ∗ inoHold γv i0 gq i1 ∗ inoCur γv (1 : Qp).half.half i1 ∗
        inoCur γv (1 : Qp).half.half i1 ∗ inoCur γv (1 : Qp).half.half i1 := by
  iintro ⟨Hh, Ha, Hb, Hc⟩
  imod inoHold_take γv i0 gq i E hE $$ Hh with ⟨#Hp, Hi⟩
  icases inoCur_agree' γv _ _ i a $$ [$Hi $Ha] with ⟨Hi, Ha, %ha⟩
  icases inoCur_agree' γv _ _ i b $$ [$Hi $Hb] with ⟨Hi, Hb, %hb⟩
  icases inoCur_agree' γv _ _ i c $$ [$Hi $Hc] with ⟨Hi, Hc, %hc⟩
  subst ha hb hc
  unfold inoCur
  ihave H1 := (ghostVar_split_half γv.ino (1 : Qp).half i).2 $$ [Hi Ha]
  · iframe Hi Ha
  ihave H2 := (ghostVar_split_half γv.ino (1 : Qp).half i).2 $$ [Hb Hc]
  · iframe Hb Hc
  imod ghostVar_update_halves (GF := GF) i1 γv.ino i i $$ H1 H2 with ⟨H1, H2⟩
  icases (ghostVar_split_half γv.ino (1 : Qp).half i1).1 $$ H1 with ⟨Hi, Ha⟩
  icases (ghostVar_split_half γv.ino (1 : Qp).half i1).1 $$ H2 with ⟨Hb, Hc⟩
  ihave Hh := inoHold_of_cur γv i0 gq i1 $$ [Hp Hi]
  · iframe Hp; unfold inoCur; iexact Hi
  imodintro
  iframe Hh Ha Hb Hc
  ipureintro; exact ⟨rfl, rfl, rfl⟩

end inohold

end backend
end EtcdGrove
end Perennial
