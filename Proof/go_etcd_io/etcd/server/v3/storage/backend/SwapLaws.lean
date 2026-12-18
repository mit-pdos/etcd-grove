/-
**The swap's laws** (#92 landing 2a, `notes/defrag-proof/plan.md`, "`finishDefrag`: the generation-indexed
backend", steps 1 and 7): the plain commit invariant's swap case (`cmtBody`'s, the commit invariant's half of the
current generation at `none` and half of the swap's data `swpTok`) is entered by the swap stop (`unsafeCommit(true)` in
`defragNonBlocking`/`defragBlocking`, holding the batch lock, `b.mu`'s write lock and `readTx`'s) and left by
`swap_back` (the catch-up's error path: the transactions restored at the same generation) or `swap_advance`
(`finishDefrag`: the database reopened, a new generation). Both need the three shares of `genCur` (the invariant's,
inside the swap case; the batch lock's and `b.mu`'s writer's, at `none`, the swapper's) and the swapper's half of
`swpTok`, which pins the data the invariant was left at.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegSnap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section swap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **What an open database keeps of its file, but the swap's data** (`dbRestF` without its `swpTok`): what the swap
stop gives the swapper of the batch lock's database beside bbolt's state. -/
def dbRestS [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γv : VDB) (gd : Gen) : IProp GF :=
  iprop(∃ i : Fs.Ino, inoCur γv (1 : Qp).half i ∗ bbolt.boltIno gd.names i ∗ bbolt.boltCloser gd.names ∗
    ⌜gd.names.lvl = 0⌝ ∗ genHist γv)

/-- `dbRestF` is `dbRestS` and the swap's data, whole. -/
theorem dbRestF_swp [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γv : VDB) (gd : Gen) :
    dbRestF (GF := GF) γv gd ⊣⊢ dbRestS γv gd ∗ ∃ X : Data, swpTok γv 1 X := by
  unfold dbRestF dbRestS
  constructor
  · iintro ⟨%i, H1, H2, H3, %h, H4, H5⟩
    iframe H5
    iexists i
    iframe H1 H2 H3 H4
    ipureintro; exact h
  · iintro ⟨⟨%i, H1, H2, H3, %h, H4⟩, H5⟩
    iexists i
    iframe H1 H2 H3 H4 H5
    ipureintro; exact h

/-- Two halves of the swap's data agree. -/
theorem swpTok_agree (γv : VDB) (q1 q2 : Qp) (D1 D2 : Data) :
    swpTok (GF := GF) γv q1 D1 ∗ swpTok γv q2 D2 ⊢ ⌜D1 = D2⌝ := by
  unfold swpTok
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  ipureintro; exact H.2

/-- **The whole of the current generation moves**: its three shares (the commit invariant's half, the batch lock's
and `b.mu`'s quarters), whatever they hold, set to `og`. -/
theorem genCur_set3 (γv : VDB) (a b c og : Option Gen) :
    genCur (GF := GF) γv (1 : Qp).half a ∗ genCur γv (1 : Qp).half.half b ∗ genCur γv (1 : Qp).half.half c ⊢
      |==> (genCur γv (1 : Qp).half og ∗ genCur γv (1 : Qp).half.half og ∗ genCur γv (1 : Qp).half.half og) := by
  unfold genCur
  iintro ⟨H1, H2, H3⟩
  icombine H2 H3 gives %h23
  obtain ⟨-, rfl⟩ := h23
  ihave H23 : ghostVar (GF := GF) γv.cur (1 : Qp).half b $$ [H2 H3]
  · iapply (ghostVar_split_half (GF := GF) γv.cur (1 : Qp).half b).2
    iframe H2 H3
  imod ghostVar_update_halves (GF := GF) og γv.cur a b $$ H1 H23 with ⟨H1, H23⟩
  iframe H1
  iapply (ghostVar_split_half (GF := GF) γv.cur (1 : Qp).half og).1 $$ H23

/-- **The swap's data, split**: from its whole (`dbRestF`'s), at a new value `D`, in two halves. -/
theorem swpTok_set (γv : VDB) (X D : Data) :
    swpTok (GF := GF) γv 1 X ⊢ |==> (swpTok γv (1 : Qp).half D ∗ swpTok γv (1 : Qp).half D) := by
  unfold swpTok
  iintro H
  imod ghostVar_update (GF := GF) D γv.swp X $$ H with H
  iapply (ghostVar_split_half (GF := GF) γv.swp 1 D).1 $$ H

/-- **The swap's data, joined**: its two halves, whole. -/
theorem swpTok_join (γv : VDB) (D : Data) :
    swpTok (GF := GF) γv (1 : Qp).half D ∗ swpTok γv (1 : Qp).half D ⊢ swpTok γv 1 D := by
  unfold swpTok
  iintro ⟨H1, H2⟩
  iapply (ghostVar_split_half (GF := GF) γv.swp 1 D).2
  iframe H1 H2

/-- **The swap stop's step inside the commit invariant** (plain mode): at the open case's half at the generation `gd`
(`dbHalf`, its share of `genCur` at `some gd`), with the batch lock's and `b.mu`'s writer's quarters at `gd` and the
swap's data whole, the current generation is set to `none` and the swap case left at `Dc`: the invariant's half of
bbolt's state comes out, with the swapper's two quarters at `none` and its half of the swap's data. -/
theorem swap_enter [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γv : VDB) (gd : Gen) (Dc X : Data) :
    dbHalf (GF := GF) γv Dc ∗ genCur γv (1 : Qp).half.half (some gd) ∗ genCur γv (1 : Qp).half.half (some gd) ∗
      swpTok γv 1 X ⊢
    |==> ((genCur γv (1 : Qp).half none ∗ swpTok γv (1 : Qp).half Dc) ∗
      bbolt.boltState gd.names (1 : Qp).half Dc ∗ genCur γv (1 : Qp).half.half none ∗
      genCur γv (1 : Qp).half.half none ∗ swpTok γv (1 : Qp).half Dc) := by
  iintro ⟨Hh, Hb, Hm, Hs⟩
  unfold dbHalf dbHalfN
  simp only [onFs_eq]
  icases Hh with ⟨%nm, %gd', Hc, %h', Hst⟩
  icases genCur_agree' γv _ _ _ _ $$ [$Hb $Hc] with ⟨Hb, Hc, %Hag⟩
  have hge : gd' = gd := (Option.some.inj Hag).symm
  subst hge
  obtain ⟨hn, -⟩ := h'
  subst hn
  imod genCur_set3 γv (some gd') (some gd') (some gd') none $$ [$Hc $Hb $Hm] with ⟨Hc, Hb, Hm⟩
  imod swpTok_set γv X Dc $$ Hs with ⟨Hs1, Hs2⟩
  imodintro
  iframe Hc Hs1 Hst Hb Hm Hs2

/-- **Back from the swap, at the same generation** (`swap_back`; the catch-up's error path, `backend.go`:
`b.batchTx.tx = b.unsafeBegin(true)`, `b.readTx.tx = b.unsafeBegin(false)`): with the swapper's two quarters of
`genCur` at `none`, its half of the swap's data at `Dc` and bbolt's half of the generation `gd` at `Dc` (the commit
invariant's, which the swap stop took out), the batch lock's quarter of the open flag (which rules out the stopped
case), the current generation goes back to `some gd` and the invariant to its open case at `Dc`; the swapper gets
its two quarters at `some gd` and the swap's data whole. -/
theorem swap_back [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (gd : Gen) (Dc : Data) (hns : gd.names.ns = γ.db.ns) :
    cmtInv γ P W Pk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half Dc ∗
      bbolt.boltState gd.names (1 : Qp).half Dc ⊢
    |={⊤}=> (dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      genCur γ.db (1 : Qp).half.half (some gd) ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ swpTok γ.db 1 Dc ∗
      ∃ m : Option Data, ghostVar γ.dmark (1 : Qp).half ((gd.db, m) : Loc × Option Data)) := by
  iintro ⟨#Hinv, Hopn, Hb, Hm, Hs, Hst⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hbody Hclose
  iunfold cmtBody at Hbody
  icases Hbody with (⟨%Dc', %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hstp, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  icases Hh with (Hh | ⟨Hc, Hs', Hsw⟩)
  · -- open: its half of the current generation is at `some _`, the swapper's at `none`
    unfold dbHalfAt
    icases Hh with ⟨%gd', Hc, -, -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc]
    exact absurd Hag.symm (Option.some_ne_none gd')
  ihave %HD := swpTok_agree γ.db _ _ _ _ $$ [$Hs $Hs']
  subst HD
  imod genCur_set3 γ.db none none none (some gd) $$ [$Hc $Hb $Hm] with ⟨Hc, Hb, Hm⟩
  ihave Hsw' := swpTok_join γ.db Dc $$ [$Hs $Hs']
  imod dmarkOkAt_move γ P dbm Dc gd.db $$ [$Hdm $Hsw] with ⟨Hdm, Hmk⟩
  imod Hclose $$ [Hc Hst Hregs Hdm] with -
  · inext
    iunfold cmtBody
    ileft
    iexists Dc, gd.db
    iframe Hfk Hregs Hdm
    ileft
    unfold dbHalfAt
    iexists gd
    iframe Hc
    isplitr
    · ipureintro; exact ⟨rfl, hns⟩
    rw [onFs_eq]; iexact Hst
  imodintro
  iframe Hopn Hb Hm Hsw' Hmk

/-- **The batch lock's database, assembled** at the generation `gd` (its history entry, its pointer `db`): its
quarter of `genCur`, bbolt's half at `D`, what it keeps of its file but the swap's data (`dbRestS`) and the swap's
data whole. -/
theorem ownDBN_mk [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (db : Loc) (γv : VDB) (gd : Gen) (D X : Data) (hdb : gd.db = db) :
    genCur (GF := GF) γv (1 : Qp).half.half (some gd) ∗ genAt γv gd.k gd ∗
      bbolt.boltState gd.names (1 : Qp).half D ∗ dbRestS γv gd ∗ swpTok γv 1 X ⊢
    ownDBN db γv gd.names D := by
  iintro ⟨Hc, #Ha, Hst, Hr, Hs⟩
  unfold ownDBN
  iexists gd
  iframe Hc Ha
  isplitr
  · ipureintro; exact ⟨hdb, rfl⟩
  rw [onFs_eq]
  iframe Hst
  iapply (dbRestF_swp γv gd).2
  iframe Hr
  iexists X; iexact Hs

/-- **The batch lock's database, taken apart** (what the swap stop does to it): its generation `gd` (pointer `db`,
names `nm`), its quarter of `genCur`, bbolt's half, `dbRestS` and the swap's data whole. -/
theorem ownDBN_split [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) :
    ownDBN (GF := GF) db γv nm D ⊢ ∃ gd : Gen, ⌜gd.db = db ∧ gd.names = nm⌝ ∗
      genCur γv (1 : Qp).half.half (some gd) ∗ genAt γv gd.k gd ∗
      bbolt.boltState gd.names (1 : Qp).half D ∗ dbRestS γv gd ∗ ∃ X : Data, swpTok γv 1 X := by
  unfold ownDBN
  simp only [onFs_eq]
  iintro ⟨%gd, Hc, #Ha, %h, Hst, Hr⟩
  iexists gd
  obtain ⟨h1, h2⟩ := h
  subst h2
  iframe Hc Ha Hst
  isplitr
  · ipureintro; exact ⟨h1, rfl⟩
  iapply (dbRestF_swp γv gd).1 $$ Hr

/-- `b.mu`'s guard's quarter of the current generation at the history entry `gd` (`genCurAt`, what `bmGuard` holds
at the whole guard). -/
theorem genCurAt_mk (γv : VDB) (q : Qp) (gd : Gen) :
    genCur (GF := GF) γv q (some gd) ∗ genAt γv gd.k gd ⊢ genCurAt γv q gd.db := by
  iintro ⟨Hc, #Ha⟩
  unfold genCurAt
  iexists gd
  iframe Hc Ha
  ipureintro; rfl

/-- `genCurAt`, taken apart. -/
theorem genCurAt_split' (γv : VDB) (q : Qp) (db : Loc) :
    genCurAt (GF := GF) γv q db ⊢ ∃ gd : Gen, genCur γv q (some gd) ∗ genAt γv gd.k gd ∗ ⌜gd.db = db⌝ := by
  unfold genCurAt
  iintro H
  iexact H

/-- **The swap entered** (plain mode; the ghost step after the swap stop, `finishDefrag`'s step 1): the batch lock's
database at its generation `gd` (`ownDBN`, at the committed data `D`), `b.mu`'s writer's quarter of the current
generation (`genCurAt`, the whole guard's) and the batch lock's quarter of the open flag (which rules out the stopped
case): the commit invariant goes to its swap case at `D` (its half of the current generation at `none`, half the swap's
data), and the swapper gets the generation `gd` whole (both halves of bbolt's state at `D`, `dbRestS`), its two quarters
at `none` and its half of the swap's data. -/
theorem swap_enter_inv [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (db db' : Loc) (nm : DBNames) (D : Data) (db0 : Loc)
    (m0 : Option Data) :
    cmtInv γ P W Pk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownDBN db γ.db nm D ∗
      genCurAt γ.db (1 : Qp).half.half db' ∗ ghostVar γ.dmark (1 : Qp).half ((db0, m0) : Loc × Option Data) ⊢
    |={⊤}=> ∃ gd : Gen, ⌜gd.db = db ∧ gd.names = nm ∧ db' = db⌝ ∗
      ⌜∀ D0, m0 = some D0 → markFacts P.SB D0 D⌝ ∗ genAt γ.db gd.k gd ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half D ∗
      bbolt.boltState nm 1 D ∗ dbRestS γ.db gd := by
  iintro ⟨#Hinv, Hopn, Hown, Hg, Hmk⟩
  icases ownDBN_split db γ.db nm D $$ Hown with ⟨%gd, %hgd, Hc, #Ha, Hst, Hr, %X, Hs⟩
  obtain ⟨hdb, hnm⟩ := hgd
  subst hnm
  icases genCurAt_split' γ.db _ db' $$ Hg with ⟨%gd2, Hm, -, %hdb2⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hc $Hm] with ⟨Hc, Hm, %Hag⟩
  have hg2 : gd = gd2 := Option.some.inj Hag
  subst hg2
  iunfold cmtInv at Hinv
  iinv Hinv with Hbody Hclose
  iunfold cmtBody at Hbody
  icases Hbody with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hstp, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  icases Hh with (Hh | ⟨Hc', -, -⟩)
  rotate_left
  · ihave %Hag' := genCur_agree γ.db _ _ _ _ $$ [$Hc $Hc']
    exact absurd Hag' (Option.some_ne_none gd)
  ihave Hh := dbHalfAt_dbHalf γ.db dbm Dc $$ Hh
  imod swap_enter γ.db gd Dc X $$ [$Hh $Hc $Hm $Hs] with ⟨⟨Hci, Hsi⟩, Hst2, Hc, Hm, Hs⟩
  ihave %HD := bbolt.boltState_agree gd.names _ _ D Dc $$ [Hst Hst2]
  · iframe Hst Hst2
  subst HD
  icases dmarkOkAt_facts γ P dbm D db0 m0 $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
  imod Hclose $$ [Hci Hsi Hregs Hdm Hmk] with -
  · inext
    iunfold cmtBody
    ileft
    iexists D, dbm
    iframe Hfk Hregs
    isplitl [Hci Hsi Hmk]
    · iright
      iframe Hci Hsi
      unfold dmarkSw
      iexists (db0, m0); iexact Hmk
    iexact Hdm
  imodintro
  iexists gd
  iframe Ha Hopn Hc Hm Hs Hr
  isplitr
  · ipureintro; exact ⟨hdb, rfl, hdb2.symm.trans hdb⟩
  isplitr
  · ipureintro; exact hmf.2
  iapply (backend.boltState_halves gd.names D).2
  iframe Hst Hst2

/-- **`swap_back` at the swapper's state** (the catch-up's error path): from what the swap stop gave (the batch lock's
generation `gd` whole: both halves of bbolt's state at `Dc`, `dbRestS`, the two quarters at `none`, the swap's data's
half), the batch lock's database at `gd` again (`ownDBN`, bbolt's other half back in the commit invariant) and
`b.mu`'s guard's quarter at `gd.db` (`genCurAt`). -/
theorem swap_back_own [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (gd : Gen) (Dc : Data) :
    cmtInv γ P W Pk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ genAt γ.db gd.k gd ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half Dc ∗
      bbolt.boltState gd.names 1 Dc ∗ dbRestS γ.db gd ⊢
    |={⊤}=> (dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownDBN gd.db γ.db gd.names Dc ∗
      genCurAt γ.db (1 : Qp).half.half gd.db ∗
      ∃ m : Option Data, ghostVar γ.dmark (1 : Qp).half ((gd.db, m) : Loc × Option Data)) := by
  iintro ⟨#Hinv, Hopn, #Ha, Hb, Hm, Hs, Hst, Hr⟩
  icases genAt_facts γ.db gd.k gd $$ Ha with %hf
  icases (backend.boltState_halves gd.names Dc).1 $$ Hst with ⟨Hst1, Hst2⟩
  imod swap_back γ P W Pk gd Dc hf.2.1 $$ [$Hinv $Hopn $Hb $Hm $Hs $Hst2] with ⟨Hopn, Hb, Hm, Hsw, Hmk⟩
  imodintro
  iframe Hopn Hmk
  isplitl [Hb Hst1 Hr Hsw]
  · iapply ownDBN_mk gd.db γ.db gd Dc Dc rfl
    iframe Hb Ha Hst1 Hr Hsw
  iapply genCurAt_mk γ.db _ gd
  iframe Hm Ha

/-- **Forward from the swap, at a new generation** (`swap_advance`; `finishDefrag`, `backend.go`: after
`bolt.Open(dbp, …)`, the database `db'` at the new names `nm'`, which the file holds at `Dc`): the history gets the
new generation `gd'` (a fresh index), the current generation is set to `some gd'` and the commit invariant goes back
to its open case at `Dc` with bbolt's half of `nm'`; the swapper gets the batch lock's database at `gd'` (`ownDBN`,
from the other half, the history's authority, the new file's inode, closer and the current file's half) and `b.mu`'s
guard's quarter at `db'`. -/
theorem swap_advance [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (db' : Loc) (nm' : DBNames) (i' : Fs.Ino) (Dc : Data)
    (hns : nm'.ns = γ.db.ns) (hlvl : nm'.lvl = γ.db.lvl) (hl0 : nm'.lvl = 0) :
    cmtInv γ P W Pk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half Dc ∗
      genHist γ.db ∗ bbolt.isBolt db' nm' ∗ bbolt.boltState nm' 1 Dc ∗ inoCur γ.db (1 : Qp).half i' ∗
      bbolt.boltIno nm' i' ∗ bbolt.boltCloser nm' ⊢
    |={⊤}=> ∃ gd' : Gen, ⌜gd'.db = db' ∧ gd'.names = nm'⌝ ∗ genAt γ.db gd'.k gd' ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownDBN db' γ.db nm' Dc ∗
      genCurAt γ.db (1 : Qp).half.half db' ∗
      ∃ m : Option Data, ghostVar γ.dmark (1 : Qp).half ((db', m) : Loc × Option Data) := by
  iintro ⟨#Hinv, Hopn, Hb, Hm, Hs, Hh, #Hdb, Hst, Hi, #Hino, Hcl⟩
  unfold genHist
  icases Hh with ⟨%m, Hh⟩
  obtain ⟨k, hk⟩ := nat_key_fresh m
  imod ghost_map_insert_persist (GF := GF) k (⟨k, db', nm'⟩ : Gen) hk $$ Hh with ⟨Hh, #He⟩
  ihave #Ha : genAt γ.db k (⟨k, db', nm'⟩ : Gen) $$ []
  · unfold genAt
    rw [onFs_eq]
    iframe He Hdb
    ipureintro; exact ⟨rfl, hns, hlvl⟩
  icases (backend.boltState_halves nm' Dc).1 $$ Hst with ⟨Hst1, Hst2⟩
  imod swap_back γ P W Pk ⟨k, db', nm'⟩ Dc hns $$ [$Hinv $Hopn $Hb $Hm $Hs $Hst2] with ⟨Hopn, Hb, Hm, Hsw, Hmk⟩
  imodintro
  iexists ⟨k, db', nm'⟩
  iframe Ha Hopn Hmk
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hb Hst1 Hi Hcl Hh Hsw]
  · iapply ownDBN_mk db' γ.db ⟨k, db', nm'⟩ Dc Dc rfl
    iframe Hb Ha Hst1 Hsw
    unfold dbRestS
    iexists i'
    iframe Hi Hino Hcl
    isplitr
    · ipureintro; exact hl0
    unfold genHist
    iexists _
    iexact Hh
  iapply genCurAt_mk γ.db _ ⟨k, db', nm'⟩
  iframe Hm Ha

end swap

end backend
end EtcdGrove
end Perennial
