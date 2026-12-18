/-
**The defragmentation mark's laws for the defragmenter** (#92 landing 2a, ledger 2026-12-17 "the backend's safe-range
delete right and append premise" and 2026-12-18 "the mark threaded into the plain commit invariant"). The plain
commit invariant's open case is at the mark's generation (`cmtBody`, `dbHalfAt`, `dmarkOkAt`); the holder of the whole
safe-range delete right (`srdRight γ b 1`: the mark's other half at `(gd, none)` and a quarter of `b.db`) is the
defragmenter, `defragNonBlocking` under `safeRangeDeleteMu.Lock()`:

- `dmark_gen`: under `b.mu.RLock()` (`odb := b.db`), its share of `b.mu`'s guard (`genCurAt`) tells the mark's
  generation `gd` is the current one, with its history entry (`genAt`: `gd.db`'s bbolt names);
- `dmark_arm`: with the batch lock's half of the delete variable at `some X` (no safe-range delete since the last
  commit: right after a commit, `ForceCommit`'s), the mark is set at `∅` (armed: the invariant's delete variable
  stays set while the mark is, so a later raise needs no batch lock);
- `dmark_begin`: the bulk read's `odb.Begin(false)` (`defragdbAndTrackLastKeys`'s parameter triple), with the armed
  mark: the swap case is refuted (the swap holds both other halves of the mark), the open case is at `gd`, and the
  mark is raised to the data `D` the read transaction sees (on an error too, at some data);
- `dmark_facts`: under the batch lock, the mark's facts at the batch lock's committed data (`markFacts P.SB D0 C`);
  during the swap they come from `swap_enter_inv` (its deposit of the mark);
- `dmark_clear`: the mark back to `none` (before `safeRangeDeleteMu.Unlock()`).

Why the arm is separate (finding, 2026-12-18): a compaction's last batch of safe-range deletes is not committed
before it releases `safeRangeDeleteMu` (`kvstore_compaction.go:80-84`: `tx.Unlock()` without `ForceCommit` on the
last batch), so when `defragNonBlocking` takes the lock, deletes may be pending; its `ForceCommit` (`backend.go:735`)
commits them. The commit invariant alone cannot tell that no delete is pending (the batch lock knows,
`dpdHalf`), so the mark can only be set (`m ≠ none → o ≠ none`) where the batch lock's half of the delete variable
is at `some _`: inside the batch lock, after a commit. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas

@[expose] public section

set_option linter.iris.dupNamespace false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions]

/-- The mark set at the empty data has its facts at any data. -/
theorem markFacts_empty (sb : GoString → Bool) (D : bbolt.Data) : markFacts sb ∅ D := by
  intro n _
  refine ⟨fun kk v hv => ?_, fun kk v _ _ k hk => ?_⟩
  · simp at hv
  · simp at hk

/-- **The mark raised to the committed data** (a set mark keeps the delete variable set). -/
theorem dmarkOkAt_raise (γ : BNames) (P : BParams) (gd : Gen) (Dc D0 : Data) :
    ⊢ dmarkOkAt (GF := GF) γ P gd Dc -∗ ghostVar γ.dmark (1 : Qp).half ((gd, some D0) : Gen × Option Data) ==∗
      dmarkOkAt γ P gd Dc ∗ ghostVar γ.dmark (1 : Qp).half ((gd, some Dc) : Gen × Option Data) := by
  unfold dmarkOkAt
  iintro ⟨%m, %o, H1, H2, %hf⟩ Hm
  icombine H1 Hm gives %he
  have he2 := he.2
  simp only [Prod.mk.injEq, true_and] at he2
  subst he2
  imod ghostVar_update_halves ((gd, some Dc) : Gen × Option Data) γ.dmark _ _ $$ H1 Hm with ⟨H1, Hm⟩
  imodintro
  isplitl [H1 H2]
  · iexists some Dc, o
    iframe H1 H2
    ipureintro
    exact ⟨fun _ => hf.1 (by simp), hf.2.1, fun D0' h => by cases h; exact markFacts_refl P.SB Dc⟩
  iexact Hm

/-- **The mark cleared** (any committed data). -/
theorem dmarkOkAt_clear (γ : BNames) (P : BParams) (gd gd0 : Gen) (Dc : Data) (m0 : Option Data) :
    ⊢ dmarkOkAt (GF := GF) γ P gd Dc -∗ ghostVar γ.dmark (1 : Qp).half ((gd0, m0) : Gen × Option Data) ==∗
      dmarkOkAt γ P gd Dc ∗ ghostVar γ.dmark (1 : Qp).half ((gd0, none) : Gen × Option Data) := by
  unfold dmarkOkAt
  iintro ⟨%m, %o, H1, H2, %hf⟩ Hm
  icombine H1 Hm gives %he
  have he2 := he.2
  simp only [Prod.mk.injEq] at he2
  obtain ⟨rfl, rfl⟩ := he2
  imod ghostVar_update_halves ((gd, none) : Gen × Option Data) γ.dmark _ _ $$ H1 Hm with ⟨H1, Hm⟩
  imodintro
  isplitl [H1 H2]
  · iexists none, o
    iframe H1 H2
    ipureintro
    exact ⟨fun h => absurd rfl h, hf.2.1, fun D0 h => by cases h⟩
  iexact Hm

/-- **`dmark_gen`**: a reader's share of `b.mu`'s guard at the database `db` (`genCurAt`, what `b.mu.RLock()` gives
`defragNonBlocking` when it reads `odb := b.db`), beside a share of the mark at the generation `gd`, with the backend
open: `gd` is the current generation, at `db`, with its history entry (its bbolt names, `isBolt`). -/
theorem dmark_gen (γ : BNames) (P : BParams) (W Pk : IProp GF) (qo q : Qp) (db : Loc) (gd : Gen) (m : Option Data) :
    cmtInv γ P W Pk ∗ bOpen γ qo ∗ genCurAt γ.db q db ∗
      ghostVar γ.dmark (1 : Qp).half ((gd, m) : Gen × Option Data) ⊢
    |={⊤}=> bOpen γ qo ∗ genCurAt γ.db q db ∗ ghostVar γ.dmark (1 : Qp).half ((gd, m) : Gen × Option Data) ∗
      genAt γ.db gd.k gd ∗ ⌜gd.db = db⌝ := by
  iintro ⟨#Hinv, Hopen, Hg, Hmk⟩
  iunfold genCurAt at Hg
  icases Hg with ⟨%g2, Hc2, #Ha2, %h2⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iexfalso
    iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
  icases Hh with (Hh | ⟨Hsw, -, -⟩)
  rotate_left
  · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hc2 $Hsw]
    exact absurd Hag (Option.some_ne_none g2)
  icases dmarkOkAt_facts γ P dbm Dc gd m $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
  iunfold dbHalfAt at Hh
  icases Hh with ⟨Hc, %hns, Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hc2 $Hc] with ⟨Hc2, Hc, %Hag⟩
  have hg : g2 = dbm := Option.some.inj Hag
  imod Hclose $$ [Hc Hh Hregs Hdm] with -
  · inext
    iunfold cmtBody
    ileft
    iexists Dc, dbm
    iframe Hfk Hregs Hdm
    ileft
    unfold dbHalfAt
    iframe Hc Hh
    ipureintro; exact hns
  imodintro
  have hgg : gd = g2 := hmf.1.trans hg.symm
  subst hgg
  iframe Hopen Hmk Ha2
  isplitl [Hc2]
  · unfold genCurAt
    iexists gd
    iframe Hc2 Ha2
    ipureintro; exact h2
  ipureintro; exact h2

/-- **`dmark_arm`**: with the batch lock's half of the delete variable at `some X` (no safe-range delete since the
last commit; the batch lock's after a commit, `dpdHalf`'s at a session whose `dl` has not grown since) and the
backend open, the whole right's half of the mark goes from `none` to `some ∅`: the mark is set, at facts that hold
of any data, and the invariant's delete variable is set (`m ≠ none → o ≠ none`), as a later raise needs
(`dmark_begin`). -/
theorem dmark_arm (γ : BNames) (P : BParams) (W Pk : IProp GF) (qo : Qp) (gd : Gen)
    (X : GMap (GoString × GoString) GoString) :
    cmtInv γ P W Pk ∗ bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half ((gd, none) : Gen × Option Data) ∗
      ghostVar γ.dpd (1 : Qp).half (some X) ⊢
    |={⊤}=> bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half ((gd, some ∅) : Gen × Option Data) ∗
      ghostVar γ.dpd (1 : Qp).half (some X) := by
  iintro ⟨#Hinv, Hopen, Hmk, Hdp⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iexfalso
    iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
  iunfold dmarkOkAt at Hdm
  icases Hdm with ⟨%m, %o, H1, H2, %hf⟩
  icases Hh with (Hh | ⟨Hc, Hs, Hsw⟩)
  rotate_left
  · iunfold dmarkSw at Hsw
    icases Hsw with ⟨%v, Hsw⟩
    iexfalso
    iapply gv_three_halves γ.dmark _ _ _ $$ [$Hsw $H1 $Hmk]
  icombine H1 Hmk gives %he
  have he2 := he.2
  simp only [Prod.mk.injEq] at he2
  obtain ⟨rfl, rfl⟩ := he2
  icombine H2 Hdp gives %ho
  have ho2 := ho.2
  subst ho2
  imod ghostVar_update_halves ((dbm, some ∅) : Gen × Option Data) γ.dmark _ _ $$ H1 Hmk with ⟨H1, Hmk⟩
  imod Hclose $$ [Hh Hregs H1 H2] with -
  · inext
    iunfold cmtBody
    ileft
    iexists Dc, dbm
    iframe Hh Hfk Hregs
    unfold dmarkOkAt
    iexists some ∅, some X
    iframe H1 H2
    ipureintro
    unfold dmFacts
    refine ⟨(fun _ h => by cases h), hf.2.1, fun D0 h => ?_⟩
    cases h
    exact markFacts_empty P.SB Dc
  imodintro
  iframe Hopen Hmk Hdp

/-- **`dmark_clear`**: the mark back to `none` (the defragmentation's last step before `safeRangeDeleteMu.Unlock()`),
open or stopped; the swap case is refuted (its two halves and this one). -/
theorem dmark_clear (γ : BNames) (P : BParams) (W Pk : IProp GF) (gd : Gen) (m : Option Data) :
    cmtInv γ P W Pk ∗ ghostVar γ.dmark (1 : Qp).half ((gd, m) : Gen × Option Data) ⊢
    |={⊤}=> ghostVar γ.dmark (1 : Qp).half ((gd, none) : Gen × Option Data) := by
  iintro ⟨#Hinv, Hmk⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, >Hds⟩)
  · icases Hh with (Hh | ⟨Hc, Hs, Hsw⟩)
    · imod dmarkOkAt_clear γ P dbm gd Dc m $$ Hdm Hmk with ⟨Hdm, Hmk⟩
      imod Hclose $$ [Hh Hregs Hdm] with -
      · inext
        iunfold cmtBody
        ileft
        iexists Dc, dbm
        iframe Hregs Hdm Hfk
        ileft; iexact Hh
      imodintro
      iexact Hmk
    · iunfold dmarkSw at Hsw
      icases Hsw with ⟨%v, Hsw⟩
      iunfold dmarkOkAt at Hdm
      icases Hdm with ⟨%m', %o, H1, -, -⟩
      iexfalso
      iapply gv_three_halves γ.dmark _ _ _ $$ [$Hsw $H1 $Hmk]
  · iunfold dmarkStop at Hds
    icases Hds with ⟨%db, %m', %o, H1, H2⟩
    icombine H1 Hmk gives %he
    have he2 := he.2
    simp only [Prod.mk.injEq] at he2
    obtain ⟨rfl, rfl⟩ := he2
    imod ghostVar_update_halves ((db, none) : Gen × Option Data) γ.dmark _ _ $$ H1 Hmk with ⟨H1, Hmk⟩
    imod Hclose $$ [H1 H2] with -
    · inext
      iunfold cmtBody
      iright
      iframe Hst
      unfold dmarkStop
      iexists db, none, o
      iframe H1 H2
    imodintro
    iexact Hmk

/-- **`dmark_facts`**: under the batch lock (its database at the committed data `C`, its quarter of the open flag),
the mark set at `D0` has its facts at `C`: `D0`'s safe-range entries are still committed, every other committed
safe-range key is above them. -/
theorem dmark_facts [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (db : Loc) (nm : DBNames) (C : Data) (gd : Gen) (D0 : Data) :
    cmtInv γ P W Pk ∗ ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ghostVar γ.dmark (1 : Qp).half ((gd, some D0) : Gen × Option Data) ⊢
    |={⊤}=> ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ghostVar γ.dmark (1 : Qp).half ((gd, some D0) : Gen × Option Data) ∗ ⌜markFacts P.SB D0 C⌝ := by
  iintro ⟨#Hinv, Hown, Hopn, Hmk⟩
  icases ownDBN_open db γ.db nm C $$ Hown with ⟨%g, %hg, Hgc, Hs, Hback⟩
  obtain ⟨hgn, -, -⟩ := hg
  subst hgn
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  icases Hh with (Hh | ⟨Hsw, -, -⟩)
  rotate_left
  · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
    exact absurd Hag (Option.some_ne_none g)
  icases dbHalfAt_agree γ.db g _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, %hgd, Hh, Hhb⟩
  ihave %HD := bbolt.boltState_agree g.names _ _ C Dc $$ [Hs Hh]
  · iframe Hs Hh
  subst HD
  icases dmarkOkAt_facts γ P dbm C gd (some D0) $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
  rw [hgd]
  imod Hclose $$ [Hh Hhb Hregs Hdm] with -
  · inext
    iunfold cmtBody
    ileft
    iexists C, g
    iframe Hregs Hdm Hfk
    ileft
    iapply Hhb $$ Hh
  imodintro
  iframe Hopn Hmk
  isplitl [Hback Hgc Hs]
  · iapply Hback $$ Hgc Hs
  ipureintro; exact hmf.2 D0 rfl

/-- A read update fired at whatever data: the update's commit gives the state back unchanged. -/
theorem readAU_fire_any [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] (γb : bbolt.BoltName)
    (Q : bbolt.Data × Nat → IProp GF) :
    AU <{ ∃∃ (q : Qp) (D : bbolt.Data) (ν : Nat), bbolt.boltStateV (GF := GF) γb q D ν }> @ ⊤ \ ↑γb.ns, ∅
      <{ bbolt.boltStateV γb q D ν, COMM Q (D, ν) }> ⊢
    |={⊤}=> ∃ p : bbolt.Data × Nat, Q p := by
  iintro Hau
  ihave Hau := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%q, %D', %ν', Hx, Hucl⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ Hx with HQ
  imodintro
  iexists (D', ν')
  iexact HQ

open Fs in
/-- **`dmark_begin`, the bulk read's `odb.Begin(false)`** (`defragdbAndTrackLastKeys`'s parameter triple, at
`odb = gd.db` and `γo = gd.names`): with the commit invariant, the backend open, the mark's generation's history entry
(`dmark_gen`), a reader slot and the armed mark at `gd` (`dmark_arm`): bbolt's read update fires in the commit
invariant's open case (the swap case is refuted: it holds the mark's other two halves), at the mark's generation, and
raises the mark to the data `D` the transaction sees (`dmarkOkAt_raise`: `markFacts D D`). On an error the mark is
raised too, at some data (the update, given back, is fired). -/
theorem dmark_begin [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (h : bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo : Qp) (gd : Gen) (D0 : Data)
    (hns : γ.db.ns = dbNs path) :
  {{ cmtInv γ P W Pk ∗ bOpen γ qo ∗ genAt γ.db gd.k gd ∗ levelTok gd.names.lvl ∗
      ghostVar γ.dmark (1 : Qp).half ((gd, some D0) : Gen × Option Data) }}
    (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ D : Data, bbolt.boltTx tx gd.names 1 (bbolt.TxView.ro D) ∗ bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half ((gd, some D) : Gen × Option Data)) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ levelTok gd.names.lvl ∗ |={⊤}=> ∃ D : Data, bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half ((gd, some D) : Gen × Option Data)) }} := by
  iintro %Φ ⟨#Hinv, Hopen, #Hga, Hlt, Hmk⟩ HΦ
  icases genAt_facts γ.db gd.k gd $$ Hga with %hf
  have hnsg : gd.names.ns = γ.db.ns := hf.2.1
  ihave #Hdb : bbolt.isBolt gd.db gd.names $$ []
  · iunfold genAt at Hga
    icases Hga with ⟨-, -, H⟩
    isimp only [onFs_eq] at H
    iexact H
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hnsg, hns]; exact cmtN_dbNs path
  ihave Hau : AU <{ ∃∃ (q : Qp) (D : Data), bbolt.boltState gd.names q D }> @ ⊤ \ ↑gd.names.ns, ∅
      <{ bbolt.boltState gd.names q D,
         COMM bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half ((gd, some D) : Gen × Option Data) }> $$ [Hopen Hmk]
  · iauintro
    unfold atomic_acc
    iunfold cmtInv at Hinv
    iinv Hinv with Hb Hclose
    try exact hE
    iunfold cmtBody at Hb
    icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
    rotate_left
    · iexfalso
      iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
    icases Hh with (Hh | ⟨Hc, Hs, Hsw⟩)
    rotate_left
    · iunfold dmarkSw at Hsw
      icases Hsw with ⟨%v, Hsw⟩
      iunfold dmarkOkAt at Hdm
      icases Hdm with ⟨%m', %o, H1, -, -⟩
      iexfalso
      iapply gv_three_halves γ.dmark _ _ _ $$ [$Hsw $H1 $Hmk]
    icases dmarkOkAt_facts γ P dbm Dc gd (some D0) $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
    rw [← hmf.1]
    iunfold dbHalfAt at Hh
    icases Hh with ⟨Hc, %hns', Hh⟩
    isimp only [onFs_eq] at Hh
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hcl
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists (1 : Qp).half, Dc
    iframe Hh
    isplit
    · iintro Hh
      imod Hcl with -
      imod Hclose $$ [Hh Hc Hregs Hdm] with -
      · inext
        iunfold cmtBody
        ileft
        iexists Dc, gd
        iframe Hregs Hfk Hdm
        ileft
        unfold dbHalfAt
        iframe Hc
        isplitr
        · ipureintro; exact hns'
        rw [onFs_eq]; iexact Hh
      imodintro
      iframe Hopen Hmk
    · iintro Hh
      imod Hcl with -
      imod dmarkOkAt_raise γ P gd Dc D0 $$ Hdm Hmk with ⟨Hdm, Hmk⟩
      imod Hclose $$ [Hh Hc Hregs Hdm] with -
      · inext
        iunfold cmtBody
        ileft
        iexists Dc, gd
        iframe Hregs Hfk Hdm
        ileft
        unfold dbHalfAt
        iframe Hc
        isplitr
        · ipureintro; exact hns'
        rw [onFs_eq]; iexact Hh
      imodintro
      iframe Hopen Hmk
  ihave Hau := bbolt.readAU_of_unversioned gd.names _ $$ Hau
  have h' := h false gd.db gd.names false (fun p => iprop(bOpen γ qo ∗
    ghostVar γ.dmark (1 : Qp).half ((gd, some p.1) : Gen × Option Data))) 1 false false false
  simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [$Hdb $Hlt $Hau] as %tx %err Hr
  icases Hr with (⟨%He, -, %D, Htx, %ν, ⟨Hopen, Hmk⟩, -⟩ | ⟨%He, -, Hlt, Hau⟩)
  · iapply HΦ
    ileft
    isplitr
    · ipureintro; exact He
    iexists D
    iframe Htx Hopen Hmk
  · iapply HΦ
    iright
    isplitr
    · ipureintro; exact He.1
    iframe Hlt
    imod readAU_fire_any gd.names (fun p => iprop(bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half ((gd, some p.1) : Gen × Option Data))) $$ Hau with ⟨%p, Hopen, Hmk⟩
    imodintro
    iexists p.1
    iframe Hopen Hmk

end proof

end EtcdGrove
end Perennial
