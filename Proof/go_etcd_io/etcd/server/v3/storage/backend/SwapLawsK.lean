/-
**The swap's laws in crash mode** (#92 landing 2b-3 stage 2, `notes/defrag-proof/plan.md`, "Landing 2b-3", "Stage 2's
design point", amendments 1 and 2): the crash commit invariant's swapping case (`cmtSwapL`: the current generation at
`none`, the swapped generation's record kept without its share of it, `dbSwapRec`, or after the swap's `Close` the old
file in its crash-left form, `dbFileDurCI`, with the swap's data `swpGen` pinning the data, the generation and the
closed bit) is
entered by `swap_enter_invK` (the ghost step after the keep-open stop, `unsafeCommit(true)`, as `swap_enter_inv` in
plain mode), left back to the live case before `Close` by `swap_back_ownK`, its record closed by `swap_closeK` (bbolt's
`DB.Close` at `.inv`, its update through the case) and its file moved to the renamed one by `swap_renameK` (the
rename's step of `swap_advance`: `inoHold_swap`'s four quarters). The reopen's step back to the live case needs crash
`Open`'s record handoff: stage 3 (`finishDefrag`'s crash path). `swap_enter_invM` is the entry in either mode.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Spec.go_etcd_io.bbolt.DB__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section swapK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The stop's two halves of the record's token, whole again (`recTokF_halves`'s converse). -/
theorem recTok_join (γ : BNames) : recTok (GF := GF) γ ∗ recTok γ ⊢ recTokF γ := by
  unfold recTok recTokF recTokD
  iintro ⟨⟨%gm, %gc, %gt, %t, %gk, %gic, %gout, #Hn, #Ht, Hk⟩,
    ⟨%gm', %gc', %gt', %t', %gk', %gic', %gout', #Hn', #Ht', Hk'⟩⟩
  icombine Hn Hn' gives %Hag
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨-, rfl, rfl, rfl⟩ := Hag
  icombine Ht Ht' gives %Hag'
  simp only [Prod.mk.injEq] at Hag'
  obtain ⟨-, -, rfl, -, -⟩ := Hag'
  iexists gm, gc, gt, t, gk, gic, gout
  iframe Hn Ht
  icombine Hk Hk' as Hk
  iexact Hk

/-- The record put back at its version without its share of the generation (`dbCrashKeep_putSame`'s
`dbSwapRec` form). -/
theorem dbSwapRec_putSame (γv : VDB) (gd : Gen) (i0 : Fs.Ino) (Dl Dn : Data) (ν : Nat)
    (hns : gd.names.ns = γv.ns) :
    dbCrashHole (GF := GF) gd.names i0 Dl Dn ν ∗ onFs (GF := GF) iprop(bbolt.boltStateV gd.names (1 : Qp).half Dn ν) ⊢
      dbSwapRec γv gd i0 Dl Dn := by
  unfold dbCrashHole dbSwapRec
  rcases hfs : theFs GF with _ | c
  · simp only [onFs_none hfs]
    iintro ⟨H, -⟩
    iexfalso; iexact H
  · simp only [onFs_some hfs]
    letI := c.S; letI := c.ok; letI := c.has
    iintro ⟨⟨Hho, -⟩, Hh⟩
    isplitr
    · ipureintro; exact hns
    iapply bbolt.boltCrashRec_putSame gd.names i0 Dl Dn ν $$ [$Hho $Hh]

/-- Two halves of the swap's data agree. -/
theorem swpGen_agree (γv : VDB) (D1 D2 : Data) (g1 g2 : Gen) (c1 c2 : Bool) :
    swpGen (GF := GF) γv (1 : Qp).half D1 g1 c1 ∗ swpGen γv (1 : Qp).half D2 g2 c2 ⊢
      swpGen γv (1 : Qp).half D1 g1 c1 ∗ swpGen γv (1 : Qp).half D2 g2 c2 ∗ ⌜D1 = D2 ∧ g1 = g2 ∧ c1 = c2⌝ := by
  unfold swpGen
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  have h := H.2
  simp only [Prod.mk.injEq] at h
  iframe H1 H2
  ipureintro; exact h

/-- **The swap entered, in crash mode** (`swap_enter_inv`'s crash form; the ghost step after the keep-open stop): the
batch lock's database at its generation `gd` (`ownDBN`, at the committed data `D`), `b.mu`'s writer's eighth of the
current generation and `defragMu`'s sixteenth (`dfGen`), and two shares of the open flag (the first rules out the
stopped case, the second is lent with the closer's half, `df_lend`). Under the crash token, the crash commit invariant
goes from its live case to its swapping case at `D` (the record's committed data, which bbolt's halves agree is `D`):
its share of the current generation and the swapper's two quarters set to `none`, the record kept without its share
(`dbSwapRec`), the swap's data retyped to `(D, gd, false)` (`swpGen`, half in the case), the record's token halved
(`recTok`, half in the case). The swapper gets the generation's history entry, its two quarters at `none`, its half of
the swap's data and of the token, the batch lock's half of bbolt's state, `dbRestS`, the lend and the closer's half. -/
theorem swap_enter_invK [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn ql : Qp) (db db' : Loc) (nm : DBNames) (D : Data) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      ownDBN db γ.db nm D ∗ genCurAt γ.db (1 : Qp).half.half.half db' ∗ dfGen γ db' ∗
      dghostVar γ.opn (DFrac.own ql) false ⊢
    |NC={⊤}=> ∃ gd : Gen, ⌜gd.db = db ∧ gd.names = nm ∧ db' = db⌝ ∗ genAt γ.db gd.k gd ∗
      dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half D gd false ∗ recTok γ ∗
      bbolt.boltState nm (1 : Qp).half D ∗ dbRestS γ.db gd ∗ dfLentTok γ ql ∗
      bbolt.boltCloserQ gd.names (1 : Qp).half := by
  iintro ⟨#Hinv, Hopn, Hown, Hg8, Hdg, Hql⟩ Hnc
  icases ownDBN_split db γ.db nm D $$ Hown with ⟨%gd, %hgd, Hc, #Ha, Hst, Hr, %X, Hs⟩
  obtain ⟨hdb, hnm⟩ := hgd
  subst hnm
  -- (gap 6) the writer's quarter: `b.mu`'s eighth, `defragRes`'s sixteenth and `dfInv`'s, lent with the closer's half
  icases genCurAt_split' γ.db _ db' $$ Hg8 with ⟨%gd2, Hm8, -, %hdb2⟩
  iunfold dfGen at Hdg
  icases Hdg with ⟨Hg16, Htok⟩
  icases genCurAt_split' γ.db _ db' $$ Hg16 with ⟨%gd3, Hm16, -, -⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hm8 $Hm16] with ⟨Hm8, Hm16, %Hag3⟩
  obtain rfl := Option.some.inj Hag3
  imod df_lend γ _ ql gd2 $$ [$Htok $Hm16 $Hql] with ⟨Hlt, Hm16, Hmi, Hcl⟩
  isimp only [onFs_eq] at Hcl
  ihave Hm := (genCur_quarter γ.db (some gd2)).2 $$ [$Hm8 $Hm16 $Hmi]
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hc $Hm] with ⟨Hc, Hm, %Hag⟩
  have hg2 : gd = gd2 := Option.some.inj Hag
  subst hg2
  -- the crash commit invariant, under the crash token
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
  iinv Hci with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hlast, Hfk, Hregs, >Hct, Hdm⟩ | Hsw | ⟨>#Hstp, -⟩)
  rotate_left
  · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hc] with Hf
    iexfalso; iexact Hf
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  -- the record's committed data is the batch lock's `D` (bbolt's halves agree), its share of the generation `gd`
  ihave Hk := later_mono (dbCrashKeep_take γ.db i Dl Dc) $$ Hk
  icases Hk with ⟨%ν, %nm', Hh, Hhole⟩
  iunfold dbHalfVN at Hh
  icases Hh with ⟨%gd', >Hc', >%hg', Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hc $Hc'] with ⟨Hc, Hc', %Hag'⟩
  injection Hag' with Hag'
  subst Hag'
  obtain ⟨hnm', hns⟩ := hg'
  subst hnm'
  isimp only [onFs_eq] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V gd.names (1 : Qp).half D).1 $$ Hst with ⟨%ν', Hst⟩
  ihave %HD := bbolt.boltStateV_agree gd.names _ _ D Dc ν' ν $$ [Hst Hh]
  · iframe Hst Hh
  obtain ⟨rfl, rfl⟩ := HD
  ihave Hh : onFs (GF := GF) iprop(bbolt.boltStateV gd.names (1 : Qp).half D ν') $$ [Hh]
  · rw [onFs_eq]; iexact Hh
  -- the three shares of the current generation to `none`, the swap's data retyped, the token halved
  imod genCur_set3 γ.db (some gd) (some gd) (some gd) none $$ [$Hc' $Hc $Hm] with ⟨Hcn, Hc, Hm⟩
  iunfold swpTok at Hs
  imod ghostVar_retype γ.db.swp X ((D, gd, false) : Data × Gen × Bool) $$ Hs with Hs
  icases (ghostVar_split_half (GF := GF) γ.db.swp 1 ((D, gd, false) : Data × Gen × Bool)).1 $$ Hs with ⟨Hs1, Hs2⟩
  icases recTokF_halves γ $$ Hct with ⟨Hr1, Hr2⟩
  imod Hclose $$ [Hcn Hr1 Hs1 Hq Hhole Hh HK Hlast Hfk Hregs Hdm] with -
  · inext
    ileft
    iunfold cmtBodyLast
    iright; ileft
    iunfold cmtSwapL
    iframe Hcn Hr1
    iexists D, Dl, i, gd
    iframe Hq HK Hlast Hfk Hregs Hdm
    ileft
    isplitl [Hs1]
    · unfold swpGen; iexact Hs1
    iapply dbSwapRec_putSame γ.db gd i Dl D ν' hns $$ [$Hhole $Hh]
  imodintro
  iframe Hnc
  iexists gd
  iframe Ha Hopn Hc Hm Hr2 Hr Hlt Hcl
  isplitr
  · ipureintro; exact ⟨hdb, rfl, hdb2.symm.trans hdb⟩
  isplitl [Hs2]
  · unfold swpGen; iexact Hs2
  iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half D).2
  iexists ν'
  iexact Hst

/-- (#92 landing 2b-3 stage 3a) **`dbRestS`'s file is a quarter's**: its quarter of `inoCur` agrees with any other
quarter at `i`, so its `boltIno` is at `i` (what the swap's laws join the case's record with, `dbSwapRec` carrying no
`boltIno`). -/
theorem dbRestS_ino [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γv : VDB) (gd : Gen) (i : Fs.Ino) :
    dbRestS (GF := GF) γv gd ∗ inoCur γv (1 : Qp).half.half i ⊢
      dbRestS γv gd ∗ inoCur γv (1 : Qp).half.half i ∗ onFs (GF := GF) iprop(bbolt.boltIno gd.names i) := by
  unfold dbRestS
  iintro ⟨⟨%i', Hq', #Hino, Hcl, %hl, Hh⟩, Hq⟩
  unfold inoCur
  icombine Hq' Hq gives %h
  obtain ⟨-, rfl⟩ := h
  isplitl [Hq' Hcl Hh]
  · iexists i'
    iframe Hq' Hino Hcl Hh
    ipureintro; exact hl
  isplitl [Hq]
  · iexact Hq
  rw [onFs_eq]; iexact Hino

/-- **Back from the swap before its `Close`, in crash mode** (`swap_back_own`'s crash form; the catch-up's error
path): from what `swap_enter_invK` gave (the swap's data at `(D, gd, false)`: the case still holds the record), under
the crash token, the commit invariant back to its live case at `D` (the record's share of the generation and the two
quarters at `some gd`, the token whole, the swap's data retyped back to `swpTok`), the batch lock's database at `gd`
again, `b.mu`'s writer's eighth and `defragMu`'s resource's part (`dfGen`), and the lent share of the open flag. -/
theorem swap_back_ownK [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn ql : Qp) (gd : Gen) (D : Data) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      genAt γ.db gd.k gd ∗ genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half D gd false ∗ recTok γ ∗ bbolt.boltState gd.names (1 : Qp).half D ∗
      dbRestS γ.db gd ∗ dfLentTok γ ql ∗ bbolt.boltCloserQ gd.names (1 : Qp).half ⊢
    |NC={⊤}=> (dghostVar γ.opn (DFrac.own qn) false ∗ ownDBN gd.db γ.db gd.names D ∗
      genCurAt γ.db (1 : Qp).half.half.half gd.db ∗ dfGen γ gd.db ∗ dghostVar γ.opn (DFrac.own ql) false) := by
  iintro ⟨#Hinv, Hopn, #Ha, Hb, Hm, Hs, Hr, Hst, Hrs, Hlt, Hcl⟩ Hnc
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
  iinv Hci with Hbody Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
  iunfold cmtBodyLast at Hbody
  icases Hbody with (⟨%Dc, %Dl, %i, -, Hk, -⟩ | Hsw | ⟨>#Hstp, -⟩)
  · -- live: its share of the current generation is at `some _`, the swapper's at `none`
    ihave Hk := later_mono (dbCrashKeep_split γ.db i Dl Dc) $$ Hk
    icases Hk with ⟨%gd', >Hc', -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc']
    exact absurd Hag (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  iunfold cmtSwapL at Hsw
  icases Hsw with ⟨>Hcn, >Hr', %Dc, %Dl, %i, %gd', Hq, Hrec, HK, Hlast, Hfk, Hregs, Hdm⟩
  icases Hrec with (⟨>Hs', Hrec⟩ | ⟨>Hs', -⟩)
  rotate_right
  · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨-, -, %h⟩
    exact absurd h.2.2 (by decide)
  icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨Hs, Hs', %h⟩
  obtain ⟨rfl, rfl, -⟩ := h
  imod genCur_set3 γ.db none none none (some gd) $$ [$Hcn $Hb $Hm] with ⟨Hcn, Hb, Hm⟩
  ihave Hsw : ghostVar (GF := GF) γ.db.swp 1 ((D, gd, false) : Data × Gen × Bool) $$ [Hs Hs']
  · iapply (ghostVar_split_half (GF := GF) γ.db.swp 1 ((D, gd, false) : Data × Gen × Bool)).2
    unfold swpGen
    iframe Hs Hs'
  imod ghostVar_retype γ.db.swp ((D, gd, false) : Data × Gen × Bool) D $$ Hsw with Hsw
  ihave Hrt := recTok_join γ $$ [$Hr $Hr']
  icases Hq with >Hq
  icases dbRestS_ino γ.db gd i $$ [$Hrs $Hq] with ⟨Hrs, Hq, Hino⟩
  imod Hclose $$ [Hcn Hrec Hq HK Hlast Hfk Hregs Hdm Hrt Hino] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists D, Dl, i
    iframe Hq HK Hlast Hfk Hregs Hrt Hdm
    iapply dbCrashKeep_join γ.db gd i Dl D
    iframe Hcn Hrec Hino
  -- (gap 6) the lend given back at `gd`
  icases (genCur_quarter γ.db (some gd)).1 $$ Hm with ⟨Hm8, Hm16, Hmi⟩
  ihave Hcl : onFs (GF := GF) (bbolt.boltCloserQ gd.names (1 : Qp).half) $$ [Hcl]
  · rw [onFs_eq]; iexact Hcl
  imod df_return γ ql gd $$ [$Hlt $Hmi $Hcl] with ⟨Htok, Hql⟩
  imodintro
  iframe Hnc Hopn Hql
  isplitl [Hb Hst Hrs Hsw]
  · iapply ownDBN_mk gd.db γ.db gd D D rfl
    iframe Hb Ha Hst Hrs
    unfold swpTok; iexact Hsw
  isplitl [Hm8]
  · iapply genCurAt_mk γ.db _ gd
    iframe Hm8 Ha
  iunfold dfGen
  iframe Htok
  iapply genCurAt_mk γ.db _ gd
  iframe Hm16 Ha

open go_etcd_io.bbolt in
/-- **The swap's `Close`, in crash mode** (the swapping-case variant of `backend__Close.lean`'s
`kvGlue_DB__CloseK`; bbolt's `DB.Close.spec` at `.inv`, unchanged): the swapper's database of the swapped generation
`gd` (its half of bbolt's state, `dbRestS`, the closer whole from its half and the lent one), its quarter of the current
generation at `none` (which refutes the live case) and a share of the open flag (the stopped case), its half of the
swap's data at `(D, gd, false)`. bbolt's update takes the record (`boltCrashRec`) out of the swapping case and leaves
the closed file, durable at `D` (`fileHoldsMDurC`), in its place; both halves of the swap's data go to `(D, gd, true)`.
The swapper keeps the current file's quarter, the inode and the history. -/
theorem swap_closeK (h : bbolt.DB.Close.spec (GF := GF) (hG := hG))
    [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [ne : FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn : Qp) (gd : Gen) (D : Data) :
    {{ cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
        genAt γ.db gd.k gd ∗ genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd false ∗
        bbolt.boltState gd.names (1 : Qp).half D ∗ dbRestS γ.db gd ∗ bbolt.boltCloserQ gd.names (1 : Qp).half }}
      (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ dghostVar γ.opn (DFrac.own qn) false ∗
        genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd true ∗
        (∃ i : Fs.Ino, inoCur γ.db (1 : Qp).half.half i ∗ bbolt.boltIno gd.names i) ∗ genHist γ.db }} := by
  obtain ⟨Sio, hino, hpath', hs1, hs2⟩ := ne.ok
  have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath'
  iintro %Φ ⟨#Hinv, Hopn, #Ha, Hb, Hs, Hst, Hrs, Hcl⟩ HΦ
  ihave %hf : ⌜gd.names.ns = dbNs gd.names.path⌝ $$ []
  · iunfold genAt at Ha
    icases Ha with ⟨-, %h, -⟩
    ipureintro; exact h.2.2.2
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hf]; exact cmtN_dbNs gd.names.path
  ihave #Hdb : bbolt.isBolt gd.db gd.names $$ []
  · iunfold genAt at Ha
    icases Ha with ⟨-, -, H⟩
    isimp only [onFs_eq] at H
    iexact H
  iunfold dbRestS at Hrs
  icases Hrs with ⟨%i, Hic, #Hino, Hcl2, -, Hh⟩
  ihave Hcl := (bbolt.boltCloser_halves gd.names).2 $$ [$Hcl $Hcl2]
  -- the update, through the commit invariant's swapping case
  ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (Dl Dn : Data), ▷ bbolt.boltCrashRec gd.names i Dl Dn }> @ ⊤ \ ↑gd.names.ns, ∅
      <{ ⌜Dn = D⌝ ∗ bbolt.fileHoldsMDurC i D, COMM notCrashed ∗ (dghostVar γ.opn (DFrac.own qn) false ∗
        genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd true ∗ inoCur γ.db (1 : Qp).half.half i) }>)
      $$ [Hopn Hb Hs Hic]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold cmtInvKcH at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
    iinv Hci with Hbody Hclose <;> try exact hE
    imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
    iunfold cmtBodyLast at Hbody
    icases Hbody with (⟨%Dc, %Dl, %i', -, Hk, -⟩ | Hsw | ⟨>#Hstp, -⟩)
    · ihave Hk := later_mono (dbCrashKeep_split γ.db i' Dl Dc) $$ Hk
      icases Hk with ⟨%gd', >Hc', -⟩
      ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc']
      exact absurd Hag (by simp)
    rotate_right
    · unfold bStopped
      icombine Hopn Hstp gives %Hcb
      exact absurd Hcb.2 (by decide)
    iunfold cmtSwapL at Hsw
    icases Hsw with ⟨Hcn, Hr', %Dc, %Dl, %i', %gd', Hq, Hrec, HK, Hrest⟩
    icases Hrec with (⟨>Hs', Hrec⟩ | ⟨>Hs', -⟩)
    rotate_right
    · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨-, -, %h⟩
      exact absurd h.2.2 (by decide)
    icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨Hs, Hs', %h⟩
    obtain ⟨rfl, rfl, -⟩ := h
    iunfold dbSwapRec at Hrec
    icases Hrec with ⟨>%hns', Hrec⟩
    isimp only [onFs_eq] at Hrec
    icases Hq with >Hq
    ihave %hi : ⌜i = i'⌝ $$ [Hic Hq]
    · unfold inoCur
      icombine Hic Hq gives %h
      ipureintro; exact h.2
    subst i'
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hcl
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists Dl, D
    iframe Hrec
    isplit
    · -- abort: the record back
      iintro Hrec
      imod Hcl with -
      imod Hclose $$ [Hcn Hr' Hs' Hrec Hq HK Hrest] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; ileft
        iunfold cmtSwapL
        iframe Hcn Hr'
        iexists D, Dl, i, gd
        iframe Hq HK Hrest
        ileft
        iframe Hs'
        iunfold dbSwapRec
        isplitr
        · ipureintro; exact hns'
        isimp only [onFs_eq]
        iframe Hrec
      imodintro
      iframe Hnc Hopn Hb Hs Hic
    · -- commit: the record taken, the durable file in its place, the swap's data closed
      iintro ⟨-, Hf⟩
      imod Hcl with -
      iunfold swpGen at Hs
      iunfold swpGen at Hs'
      imod ghostVar_update_halves (GF := GF) ((D, gd, true) : Data × Gen × Bool) γ.db.swp _ _ $$ Hs Hs'
        with ⟨Hs, Hs'⟩
      imod Hclose $$ [Hcn Hr' Hs' Hf Hq HK Hrest] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; ileft
        iunfold cmtSwapL
        iframe Hcn Hr'
        iexists D, Dl, i, gd
        iframe Hq HK Hrest
        iright
        isplitl [Hs']
        · unfold swpGen; iexact Hs'
        isimp only [dbFileDurCI, onFs_eq]
        unfold bbolt.fileHoldsMDurCI
        ileft; iexact Hf
      imodintro
      iframe Hnc Hopn Hb Hic
      unfold swpGen; iexact Hs
  have h' := h (bbolt.CloseHold.inv true iprop(dghostVar γ.opn (DFrac.own qn) false ∗
    genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd true ∗ inoCur γ.db (1 : Qp).half.half i))
    gd.db gd.names i D
  simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, bbolt.ncAU] at h'
  wp_apply h' $$ [$Hdb $Hino $Hst $Hcl $Hau] as %err ⟨-, Hres⟩
  icases Hres with (⟨%He, Hopn, Hb, Hs, Hic⟩ | %Hbad)
  rotate_left
  · exact absurd hne Hbad
  iapply HΦ
  iframe Hopn Hb Hs Hh
  isplitr
  · ipureintro; exact He
  iexists i
  iframe Hic Hino

/-- **The rename's step of the swap, in crash mode** (`swap_advance`'s first part; `finishDefrag`'s crash path at the
rename's commit point, inside the caller's hook, at any mask `E` holding the commit invariant's and the quarters'
namespaces): after the swap's `Close` (the swap's data at `(D, gd, true)`: the case holds the old file `i`), the opener's
share of the current file (`inoHold`, the caller's) and the two other quarters (`dbRestS`'s, the path claim's)
exchanged with the case's by `inoHold_swap` to the renamed file `i1`, which the synced temporary database left durable at
`D` (`dbFileDurC i1 D`, into the case in its crash-left form); the old file comes out (`dbFileDurCI i D`). (#92 landing
2b-3 stage 3a) At a mask; the files in the crash-left form. -/
theorem swap_renameK
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (qn : Qp) (gd : Gen) (D : Data) (i0 : Fs.Ino) (gq : GName) (i b c i1 : Fs.Ino) (E : CoPset)
    (hE : (↑cmtN : CoPset) ⊆ E ∧ (↑inoMN : CoPset) ⊆ E) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ swpGen γ.db (1 : Qp).half D gd true ∗ inoHold γ.db i0 gq i ∗
      inoCur γ.db (1 : Qp).half.half b ∗ inoCur γ.db (1 : Qp).half.half c ∗ dbFileDurC i1 D ∗ token γt ⊢
    |={E}=> (token γt ∗ ⌜b = i ∧ c = i⌝ ∗ dghostVar γ.opn (DFrac.own qn) false ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpGen γ.db (1 : Qp).half D gd true ∗ inoHold γ.db i0 gq i1 ∗ inoCur γ.db (1 : Qp).half.half i1 ∗
      inoCur γ.db (1 : Qp).half.half i1 ∗ dbFileDurCI i D) := by
  iintro ⟨#Hinv, Hopn, Hb, Hs, Hho, Hqb, Hqc, Hf1, Htok⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hci⟩
  iinv Hci with Hbody Hclose <;> try exact hE.1
  -- osAUnc returns notCrashed before commit. The opener still
  -- owns the token that the crashed branch would require.
  icases Hbody with (Hbody | ⟨-, >Htok'⟩)
  rotate_right
  · iexfalso; iapply token_exclusive γt $$ Htok Htok'
  iunfold cmtBodyLast at Hbody
  icases Hbody with (⟨%Dc, %Dl, %i', -, Hk, -⟩ | Hsw | ⟨>#Hstp, -⟩)
  · ihave Hk := later_mono (dbCrashKeep_split γ.db i' Dl Dc) $$ Hk
    icases Hk with ⟨%gd', >Hc', -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hb $Hc']
    exact absurd Hag (by simp)
  rotate_right
  · unfold bStopped
    icombine Hopn Hstp gives %Hcb
    exact absurd Hcb.2 (by decide)
  iunfold cmtSwapL at Hsw
  icases Hsw with ⟨Hcn, Hr', %Dc, %Dl, %i', %gd', >Hq, Hrec, HK, Hrest⟩
  icases Hrec with (⟨>Hs', -⟩ | ⟨>Hs', >Hf⟩)
  · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨-, -, %h⟩
    exact absurd h.2.2 (by decide)
  icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hs $Hs'] with ⟨Hs, Hs', %h⟩
  obtain ⟨rfl, rfl, -⟩ := h
  imod inoHold_swap γ.db i0 gq i i' b c i1 _ (inoMN_sub_diff_cmt E hE.2) $$ [$Hho $Hq $Hqb $Hqc] with
    ⟨%hab, Hho, Hq, Hqb, Hqc⟩
  obtain ⟨rfl, rfl, rfl⟩ := hab
  ihave Hf1 := dbFileDurC_CI i1 D $$ Hf1
  imod Hclose $$ [Hcn Hr' Hs' Hf1 Hq HK Hrest] with -
  · inext
    ileft
    iunfold cmtBodyLast
    iright; ileft
    iunfold cmtSwapL
    iframe Hcn Hr'
    iexists D, Dl, i1, gd
    iframe Hq HK Hrest
    iright
    iframe Hs' Hf1
  imodintro
  iframe Htok Hopn Hb Hs Hho Hqb Hqc Hf
  ipureintro; exact ⟨rfl, rfl⟩

end swapK

section swpHeldS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What the swapper holds of the swap, by the mode**: in plain mode its half of the swap's data and the commit
invariant's half of bbolt's state, which the swap stop took out (`swap_enter_inv`); in crash mode its half of the swap's
data with the generation and the closed bit, and half the record's token (`swap_enter_invK`: bbolt's other half stays in
the record, in the swapping case). -/
def swpHeld (γ : BNames) (md : BMode hlc GF) (gd : Gen) (D : Data) : IProp GF :=
  match md with
  | .plain => iprop(swpTok γ.db (1 : Qp).half D ∗ onFs (GF := GF) (bbolt.boltState gd.names (1 : Qp).half D))
  | .crash _ _ _ _ _ _ _ _ _ _ => iprop(swpGen γ.db (1 : Qp).half D gd false ∗ recTok γ)

end swpHeldS

section swapK2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The swap entered, in the backend's mode** (#92 landing 2b-3 stage 2, the keep-open stop's crash entry): after
`unsafeCommit(true)`'s keep-open stop (`kpOut`, mode-generic: in crash mode an ordinary commit point), the batch lock's
database and the writer's shares go to the swap, `swap_enter_inv` in plain mode, `swap_enter_invK` in crash mode, under
the crash token; what differs is held by mode (`swpHeld`). -/
theorem swap_enter_invM [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (md : BMode HasLC.hasLC GF) (qn ql : Qp) (db db' : Loc) (nm : DBNames) (D : Data) :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      ownDBN db γ.db nm D ∗ genCurAt γ.db (1 : Qp).half.half.half db' ∗ dfGen γ db' ∗
      dghostVar γ.opn (DFrac.own ql) false ⊢
    |NC={⊤}=> ∃ gd : Gen, ⌜gd.db = db ∧ gd.names = nm ∧ db' = db⌝ ∗ genAt γ.db gd.k gd ∗
      dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗ swpHeld γ md gd D ∗
      bbolt.boltState nm (1 : Qp).half D ∗ dbRestS γ.db gd ∗ dfLentTok γ ql ∗
      bbolt.boltCloserQ gd.names (1 : Qp).half := by
  cases md with
  | plain =>
    iintro ⟨#Hc, Hopn, Hown, Hg8, Hdg, Hql⟩
    iapply ncfupd_of_fupd
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    imod swap_enter_inv γ P W Pk qn ql db db' nm D $$ [$Hc $Hopn $Hown $Hg8 $Hdg $Hql] with
      ⟨%gd, %hg, #Ha, Hopn, Hb, Hm, Hs, Hst, Hr, Hlt, Hcl⟩
    obtain ⟨hdb, rfl, hdb'⟩ := hg
    icases (backend.boltState_halves gd.names D).1 $$ Hst with ⟨Hst1, Hst2⟩
    imodintro
    iexists gd
    iframe Ha Hopn Hb Hm Hst1 Hr Hlt Hcl
    isplitr
    · ipureintro; exact ⟨hdb, rfl, hdb'⟩
    simp only [swpHeld]
    iframe Hs
    rw [onFs_eq]; iexact Hst2
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH, swpHeld]
    iintro ⟨#Hc, Hopn, Hown, Hg8, Hdg, Hql⟩ Hnc
    imod swap_enter_invK γ P W Pk Pkh Pr Hk KB IC Out gic gout γt qn ql db db' nm D $$
      [$Hc $Hopn $Hown $Hg8 $Hdg $Hql] Hnc with ⟨Hnc, %gd, %hg, #Ha, Hopn, Hb, Hm, Hs, Hrt, Hst, Hr, Hlt, Hcl⟩
    imodintro
    iframe Hnc
    iexists gd
    iframe Ha Hopn Hb Hm Hs Hrt Hst Hr Hlt Hcl
    ipureintro; exact hg

end swapK2

end backend
end EtcdGrove
end Perennial
