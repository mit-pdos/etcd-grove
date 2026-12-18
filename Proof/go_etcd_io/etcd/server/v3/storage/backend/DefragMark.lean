/-
**The defragmentation mark's laws for the defragmenter** (#92 landing 2a, ledger 2026-12-17 "the backend's safe-range
delete right and append premise" and 2026-12-18 "the mark threaded into the plain commit invariant"; landing 2a-bis,
B1/B2). The plain commit invariant holds half the mark (`dmarkOk`, no generation since 2a-bis B2); the holder of the
whole safe-range delete right (`srdRight γ b 1`: the mark's other half at `none`) is the defragmenter,
`defragNonBlocking` under `safeRangeDeleteMu.Lock()`, which also holds `defragMu`'s resource (`defragRes`: `b.db`'s
quarter and an eighth of the current generation):

- `defragRes_gen`: `defragMu`'s resource names the current generation `gd`, with its history entry (`genAt`:
  `gd.db`'s bbolt names) and `b.db`'s quarter at `gd.db` (what `odb := b.db` reads);
- `dmark_arm`: with the batch lock's half of the delete variable at `some X` (no safe-range delete since the last
  commit: right after a commit, `ForceCommit`'s), the mark is set at `∅` (armed: the invariant's delete variable
  stays set while the mark is, so a later raise needs no batch lock);
- `dmark_begin`: the bulk read's `odb.Begin(false)` (`defragdbAndTrackLastKeys`'s parameter triple), with the armed
  mark and `defragRes`'s share of the current generation: the swap case is refuted (its half of `genCur` is at
  `none`), the open case is at `gd`, and the mark is raised to the data `D` the read transaction sees (on an error
  too, at some data);
- `dmark_facts`: under the batch lock, the mark's facts at the batch lock's committed data (`markFacts P.SB D0 C`);
  `dmark_swapFacts`: during the swap, at the swapped data;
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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws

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
  refine ⟨fun kk v hv => ?_, fun kk v _ _ k hk => ?_, fun h => ?_⟩
  · simp at hv
  · simp at hk
  · simp at h

instance fkRd_timeless_dm (γ : BNames) (P : BParams) (rv : RView) :
    Timeless (fkRd (GF := GF) γ P rv) := by
  unfold fkRd fkRdF fkVR okRd okOpen; infer_instance

/-- **The committed safe-range keys are well formed** (`P.KV`, under the bit `fkV` of the compaction keys' ghost
value, `g.1.1`): a reader's lower bound at a readers' state gives its committed data's entries `fkEnt`. -/
theorem fkRd_wf (γ : BNames) (P : BParams) (g : FkG) (Dc : Data) (h1 : g.1.1 = true) :
    fkVR (GF := GF) γ g ∗ fkRd γ P (Dc, ⟨∅, W64 0⟩) ⊢ ⌜entWfD (fkEnt P) Dc⌝ := by
  unfold fkRd fkRdF
  iintro ⟨#Hv, ⟨%f, %g', -, #Hv', %hok⟩, -, -⟩
  unfold fkVR
  icombine Hv Hv' gives %he
  have he2 := he.2
  subst he2
  ipureintro
  exact (hok.1.2.1 h1).1

/-- **The bulk copy's premise** (`bulkFits`) of the bulk read's data: bbolt's entry bounds (`boltTx_fit`), the
safe-range keys well formed (`P.KV`, `fkRd_wf`) and well-formed keys within `MaxKeySize` (mvcc's revision keys,
`bucketKeyOk`: 17 or 18 bytes). -/
theorem bulkFits_of (P : BParams) (D : Data)
    (hfit : ∀ (n : GoString) (m : BktData) (k x : GoString), D.lookup n = some m → m.lookup k = some x →
      0 < k.length ∧ k.length + x.length ≤ bbolt.bboltEntryMax)
    (hwf : entWfD (fkEnt P) D) (hsb : P.SB go!"key" = true)
    (hkv : ∀ k, P.KV k → k.length ≤ bbolt.maxKeySize) : bulkFits D := by
  intro md hmd k v hv
  have h1 := hfit _ md k v hmd hv
  have hd : dget D go!"key" k = some v := by rw [dget_bktOf]; simp [bktOf, hmd, hv]
  have hk := (hwf go!"key" k v hd).2 hsb
  exact ⟨by omega, hkv k hk, h1.2⟩

/-- **The mark raised to the committed data** (a set mark keeps the delete variable set). -/
theorem dmarkOk_raise (γ : BNames) (P : BParams) (Dc D0 : Data) :
    ⊢ dmarkOk (GF := GF) γ P Dc -∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ==∗
      dmarkOk γ P Dc ∗ ghostVar γ.dmark (1 : Qp).half (some Dc : Option Data) := by
  unfold dmarkOk
  iintro ⟨%m, %o, H1, H2, %hf⟩ Hm
  icombine H1 Hm gives %he
  have he2 := he.2
  subst he2
  imod ghostVar_update_halves (some Dc : Option Data) γ.dmark _ _ $$ H1 Hm with ⟨H1, Hm⟩
  imodintro
  isplitl [H1 H2]
  · iexists some Dc, o
    iframe H1 H2
    ipureintro
    exact ⟨fun _ => hf.1 (by simp), hf.2.1, fun D0' h => by cases h; exact markFacts_refl P.SB Dc⟩
  iexact Hm

/-- **The mark cleared** (any committed data). -/
theorem dmarkOk_clear (γ : BNames) (P : BParams) (Dc : Data) (m0 : Option Data) :
    ⊢ dmarkOk (GF := GF) γ P Dc -∗ ghostVar γ.dmark (1 : Qp).half m0 ==∗
      dmarkOk γ P Dc ∗ ghostVar γ.dmark (1 : Qp).half (none : Option Data) := by
  unfold dmarkOk
  iintro ⟨%m, %o, H1, H2, %hf⟩ Hm
  icombine H1 Hm gives %he
  have he2 := he.2
  subst he2
  imod ghostVar_update_halves (none : Option Data) γ.dmark _ _ $$ H1 Hm with ⟨H1, Hm⟩
  imodintro
  isplitl [H1 H2]
  · iexists none, o
    iframe H1 H2
    ipureintro
    exact ⟨fun h => absurd rfl h, hf.2.1, fun D0 h => by cases h⟩
  iexact Hm

/-- **`defragRes_gen`** (2a-bis B1, in place of 2a's `dmark_gen`): `defragMu`'s resource names the current generation
`gd` (its sixteenth of `genCur` (gap 6: `dfInv` holds the other), its history entry: `gd.db`'s bbolt names, `isBolt`) and holds `b.db`'s quarter at `gd.db`
(so `odb := b.db` under `b.mu.RLock()` reads `gd.db`, by the field's agreement). -/
theorem defragRes_gen (γ : BNames) (P : BParams) (b : Loc) :
    defragRes (GF := GF) γ P b ⊢ ∃ gd : Gen, bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} gd.db ∗
      genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗ genAt γ.db gd.k gd ∗
      (bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} gd.db -∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) -∗
        defragRes γ P b) := by
  unfold defragRes dfGen genCurAt
  iintro ⟨%db, Hdb, ⟨%gd, Hc, #Ha, %h⟩, Htok⟩
  subst h
  iexists gd
  iframe Hdb Hc Ha
  iintro Hdb Hc
  iexists gd.db
  iframe Hdb Htok
  iexists gd
  iframe Hc Ha
  ipureintro; rfl

/-- **`dmark_arm`**: with the batch lock's half of the delete variable at `some X` (no safe-range delete since the
last commit; the batch lock's after a commit, `dpdHalf`'s at a session whose `dl` has not grown since) and the
backend open, the whole right's half of the mark goes from `none` to `some ∅`: the mark is set, at facts that hold
of any data, and the invariant's delete variable is set (`m ≠ none → o ≠ none`), as a later raise needs
(`dmark_begin`). Open or swapping, the commit invariant holds the mark (`dmarkOk`). -/
theorem dmark_arm (γ : BNames) (P : BParams) (W Pk : IProp GF) (qo : Qp)
    (X : GMap (GoString × GoString) GoString) :
    cmtInv γ P W Pk ∗ bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (none : Option Data) ∗
      ghostVar γ.dpd (1 : Qp).half (some X) ⊢
    |={⊤}=> bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data) ∗
      ghostVar γ.dpd (1 : Qp).half (some X) := by
  iintro ⟨#Hinv, Hopen, Hmk, Hdp⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iexfalso
    iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
  iunfold dmarkOk at Hdm
  icases Hdm with ⟨%m, %o, H1, H2, %hf⟩
  icombine H1 Hmk gives %he
  have he2 := he.2
  subst he2
  icombine H2 Hdp gives %ho
  have ho2 := ho.2
  subst ho2
  imod ghostVar_update_halves (some ∅ : Option Data) γ.dmark _ _ $$ H1 Hmk with ⟨H1, Hmk⟩
  imod Hclose $$ [Hh Hregs H1 H2] with -
  · inext
    iunfold cmtBody
    ileft
    iexists Dc, dbm
    iframe Hh Hfk Hregs
    unfold dmarkOk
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
open, swapping or stopped. -/
theorem dmark_clear (γ : BNames) (P : BParams) (W Pk : IProp GF) (m : Option Data) :
    cmtInv γ P W Pk ∗ ghostVar γ.dmark (1 : Qp).half m ⊢
    |={⊤}=> ghostVar γ.dmark (1 : Qp).half (none : Option Data) := by
  iintro ⟨#Hinv, Hmk⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, >Hds⟩)
  · imod dmarkOk_clear γ P Dc m $$ Hdm Hmk with ⟨Hdm, Hmk⟩
    imod Hclose $$ [Hh Hregs Hdm] with -
    · inext
      iunfold cmtBody
      ileft
      iexists Dc, dbm
      iframe Hh Hregs Hdm Hfk
    imodintro
    iexact Hmk
  · iunfold dmarkStop at Hds
    icases Hds with ⟨%m', %o, H1, H2⟩
    icombine H1 Hmk gives %he
    have he2 := he.2
    subst he2
    imod ghostVar_update_halves (none : Option Data) γ.dmark _ _ $$ H1 Hmk with ⟨H1, Hmk⟩
    imod Hclose $$ [H1 H2] with -
    · inext
      iunfold cmtBody
      iright
      iframe Hst
      unfold dmarkStop
      iexists none, o
      iframe H1 H2
    imodintro
    iexact Hmk

/-- **`dmark_facts`**: under the batch lock (its database at the committed data `C`, its quarter of the open flag),
the mark set at `D0` has its facts at `C`: `D0`'s safe-range entries are still committed, every other committed
safe-range key is above them. -/
theorem dmark_facts [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] [FsNoErrAll]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (db : Loc) (nm : DBNames) (C : Data) (D0 : Data) :
    cmtInv γ P W Pk ∗ ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ⊢
    |={⊤}=> ownDBN db γ.db nm C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ∗ ⌜markFacts P.SB D0 C⌝ := by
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
  icases Hh with (Hh | ⟨Hsw, -⟩)
  rotate_left
  · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
    exact absurd Hag (Option.some_ne_none g)
  icases dbHalfAt_agree γ.db g _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, -, Hh, Hhb⟩
  ihave %HD := bbolt.boltState_agree g.names _ _ C Dc $$ [Hs Hh]
  · iframe Hs Hh
  subst HD
  icases dmarkOk_facts γ P C (some D0) $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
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
  ipureintro; exact hmf D0 rfl

/-- **`dmark_swapFacts`** (2a-bis B2: `swap_enter_inv` no longer takes the mark): during the swap (the swapper's
quarter of `genCur` at `none`, its half of the swap's data at `D`, the batch lock's quarter of the open flag), the
mark set at `D0` has its facts at the swapped data `D` (the commit invariant's swap case keeps `dmarkOk` at `D`). -/
theorem dmark_swapFacts (γ : BNames) (P : BParams) (W Pk : IProp GF) (qn : Qp) (D D0 : Data) :
    cmtInv γ P W Pk ∗ genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half D ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ⊢
    |={⊤}=> genCur γ.db (1 : Qp).half.half none ∗ swpTok γ.db (1 : Qp).half D ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ∗
      ⌜markFacts P.SB D0 D⌝ := by
  iintro ⟨#Hinv, Hgc, Hsw, Hopn, Hmk⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  icases Hh with (Hh | ⟨Hc, Hs⟩)
  · unfold dbHalfAt
    icases Hh with ⟨Hc, -, -⟩
    ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hc]
    exact absurd Hag.symm (Option.some_ne_none dbm)
  ihave %HD := swpTok_agree γ.db _ _ _ _ $$ [$Hsw $Hs]
  subst HD
  icases dmarkOk_facts γ P D (some D0) $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
  imod Hclose $$ [Hc Hs Hregs Hdm] with -
  · inext
    iunfold cmtBody
    ileft
    iexists D, dbm
    iframe Hregs Hdm Hfk
    iright
    iframe Hc Hs
  imodintro
  iframe Hgc Hsw Hopn Hmk
  ipureintro; exact hmf D0 rfl

/-- The batch lock's ghost share, opened at its delete variable (with its deleted entries missing from the
writer's contents, `dlsS`). -/
theorem batchGhostAt_dpd (γ : BNames) (P : BParams) (st : BSess) (free c : Bool) :
    batchGhostAt (GF := GF) γ P st free c ⊢
      ⌜dlsS P st⌝ ∗ dpdHalf γ P st ∗ (dpdHalf γ P st -∗ batchGhostAt γ P st free c) := by
  unfold batchGhostAt batchViewQ fkHalf
  iintro ⟨⟨%L, Hv, %Hdl⟩, %n, %w, %u, Hr, Ha, Hm, Hu, Ho, Ht, ⟨Hf1, Hf2, Hd⟩, #Hbr, %Hbg⟩
  isplitr
  · ipureintro; exact Hdl.1
  iframe Hd
  iintro Hd
  isplitl [Hv]
  · iexists L; iframe Hv; ipureintro; exact Hdl
  iexists n, w, u
  iframe Hr Ha Hm Hu Ho Ht Hf1 Hf2 Hd Hbr
  ipureintro; exact Hbg

/-- The batch lock's physical share, opened at its database. -/
theorem batchPhys_db (γ : BNames) (P : BParams) (b t db : Loc) (st : BSess) :
    batchPhys (GF := GF) γ P b t db st ⊢
      ownDBN db γ.db st.nm st.C ∗ (ownDBN db γ.db st.nm st.C -∗ batchPhys γ P b t db st) := by
  unfold batchPhys
  iintro ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu, #Hbdb, HrB⟩
  iframe Hdb
  iintro Hdb
  iexists hk
  iframe Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Htxdb Hmu Hbdb HrB

/-- **`dmark_armObs`, the arm inside `ForceCommit`** (`ForceCommit.specObs`'s observation, run under the batch lock
after its commit, at a state with nothing pending, `st.S = st.C`): in plain mode, with the commit invariant and the
whole right's half of the mark at `none`, the delete variable is set to the session's deleted entries (missing from
the committed data, `dlsS`) and the mark armed at `some ∅` (`dmark_arm`'s step). -/
theorem dmark_armObs (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b : Loc) (qo : Qp) :
    cmtInv γ P W Pk ∗ bModeTag γ none ∗ ghostVar γ.dmark (1 : Qp).half (none : Option Data) ⊢
      batchSyncObs γ P W Pk Pr b qo (ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data)) := by
  iintro ⟨#Hinv, #Htag, Hmk⟩
  iunfold batchSyncObs
  iintro %st %t %db %hst Hph Hg HW HPk HPr Hopen Hnc
  obtain ⟨-, hSC⟩ := hst
  icases batchGhostAt_dpd γ P st true false $$ Hg with ⟨%hdl, Hd, Hgb⟩
  icases batchPhys_db γ P b t db st $$ Hph with ⟨Hown, Hphb⟩
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iunfold ownDBN at Hown
    icases Hown with ⟨%g, -, -, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  icases ownDBN_open db γ.db st.nm st.C $$ Hown with ⟨%g, %hg, Hgc, Hs, Hback⟩
  obtain ⟨hgn, -, -⟩ := hg
  rw [← hgn]
  unfold dpdHalf
  icases Hd with ⟨%o, H1, -, H2⟩
  icases H2 with (#Hpl | ⟨#Hcr, -⟩)
  rotate_left
  · ihave %hc := dpdCrash_tag γ none $$ [$Hcr $Htag]
    simp at hc
  iunfold cmtInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold cmtBody at Hb
  icases Hb with (⟨%Dc, %dbm, >Hh, #Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iexfalso
    iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
  icases Hh with (Hh | ⟨Hsw, -⟩)
  rotate_left
  · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
    exact absurd Hag (Option.some_ne_none g)
  icases dbHalfAt_agree γ.db g _ dbm Dc $$ [$Hgc $Hh] with ⟨Hgc, -, Hh, Hhb⟩
  ihave %HD := bbolt.boltState_agree g.names _ _ st.C Dc $$ [Hs Hh]
  · iframe Hs Hh
  subst HD
  iunfold dmarkOk at Hdm
  icases Hdm with ⟨%m, %o', G1, G2, %hf⟩
  icombine G1 Hmk gives %he
  have he2 := he.2
  subst he2
  imod ghostVar_update_halves (some (dlR P st.dl) : Option (GMap (GoString × GoString) GoString)) γ.dpd _ _
    $$ G2 H1 with ⟨G2, H1⟩
  imod ghostVar_update_halves (some ∅ : Option Data) γ.dmark _ _ $$ G1 Hmk with ⟨G1, Hmk⟩
  have hab : dlAbsent (dlR P st.dl) st.C := by rw [← hSC]; exact dlAbsent_of_dlsS hdl
  imod Hclose $$ [Hh Hhb Hregs G1 G2] with -
  · inext
    iunfold cmtBody
    ileft
    iexists st.C, g
    iframe Hfk Hregs
    isplitl [Hh Hhb]
    · ileft; iapply Hhb $$ Hh
    unfold dmarkOk
    iexists some ∅, some (dlR P st.dl)
    iframe G1 G2
    ipureintro
    unfold dmFacts
    refine ⟨(fun _ h => by cases h), fun X hX => ?_, fun D0 h => ?_⟩
    · cases hX; exact hab
    · cases h; exact markFacts_empty P.SB st.C
  imodintro
  iframe HW HPk HPr Hopen Hnc Hmk
  isplitl [Hphb Hback Hgc Hs]
  · iapply Hphb
    iapply Hback $$ Hgc Hs
  iapply Hgb
  iexists some (dlR P st.dl)
  iframe H1
  isplitr
  · ipureintro; intro X hX; cases hX; rfl
  ileft; iexact Hpl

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
`odb = gd.db` and `γo = gd.names`): with the commit invariant, the backend open, a share of the current generation at
`gd` (`defragMu`'s resource's eighth, `defragRes_gen`, 2a-bis B1) with its history entry, a reader slot and the armed
mark (`dmark_arm`): bbolt's read update fires in the commit invariant's open case (the swap case is refuted: its half of
`genCur` is at `none`), at the generation `gd`, and raises the mark to the data `D` the transaction sees
(`dmarkOk_raise`: `markFacts D D`). On an error the mark is raised too, at some data (the update, given back, is
fired). -/
theorem dmark_begin [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (h : bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo q : Qp) (gd : Gen) (D0 : Data)
    (g : FkG) (hg1 : g.1.1 = true) (hns : γ.db.ns = dbNs path) :
  {{ cmtInv γ P W Pk ∗ bOpen γ qo ∗ genCur γ.db q (some gd) ∗ genAt γ.db gd.k gd ∗ levelTok gd.names.lvl ∗
      fkVR γ g ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) }}
    (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ genCur γ.db q (some gd) ∗ ∃ D : Data, bbolt.boltTx tx gd.names 1 (bbolt.TxView.ro D) ∗
        bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data) ∗ ⌜entWfD (fkEnt P) D⌝) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ levelTok gd.names.lvl ∗ |={⊤}=> genCur γ.db q (some gd) ∗ ∃ D : Data, bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half (some D : Option Data)) }} := by
  iintro %Φ ⟨#Hinv, Hopen, Hgc, #Hga, Hlt, #Hfv, Hmk⟩ HΦ
  icases genAt_facts γ.db gd.k gd $$ Hga with %hf
  have hnsg : gd.names.ns = γ.db.ns := hf.2.1
  ihave #Hdb : bbolt.isBolt gd.db gd.names $$ []
  · iunfold genAt at Hga
    icases Hga with ⟨-, -, H⟩
    isimp only [onFs_eq] at H
    iexact H
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hnsg, hns]; exact cmtN_dbNs path
  ihave Hau : AU <{ ∃∃ (q' : Qp) (D : Data), bbolt.boltState gd.names q' D }> @ ⊤ \ ↑gd.names.ns, ∅
      <{ bbolt.boltState gd.names q' D,
         COMM genCur γ.db q (some gd) ∗ bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data) ∗
           ⌜entWfD (fkEnt P) D⌝ }> $$ [Hgc Hopen Hmk]
  · iauintro
    unfold atomic_acc
    iunfold cmtInv at Hinv
    iinv Hinv with Hb Hclose
    try exact hE
    iunfold cmtBody at Hb
    icases Hb with (⟨%Dc, %dbm, >Hh, >#Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
    rotate_left
    · iexfalso
      iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
    ihave %hwf := fkRd_wf γ P g Dc hg1 $$ [$Hfv $Hfk]
    icases Hh with (Hh | ⟨Hsw, -⟩)
    rotate_left
    · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
      exact absurd Hag (Option.some_ne_none gd)
    iunfold dbHalfAt at Hh
    icases Hh with ⟨Hc, %hns', Hh⟩
    icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc] with ⟨Hgc, Hc, %Hag⟩
    have hge : dbm = gd := (Option.some.inj Hag).symm
    subst hge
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
        iexists Dc, dbm
        iframe Hregs Hfk Hdm
        ileft
        unfold dbHalfAt
        iframe Hc
        isplitr
        · ipureintro; exact hns'
        rw [onFs_eq]; iexact Hh
      imodintro
      iframe Hgc Hopen Hmk
    · iintro Hh
      imod Hcl with -
      imod dmarkOk_raise γ P Dc D0 $$ Hdm Hmk with ⟨Hdm, Hmk⟩
      imod Hclose $$ [Hh Hc Hregs Hdm] with -
      · inext
        iunfold cmtBody
        ileft
        iexists Dc, dbm
        iframe Hregs Hfk Hdm
        ileft
        unfold dbHalfAt
        iframe Hc
        isplitr
        · ipureintro; exact hns'
        rw [onFs_eq]; iexact Hh
      imodintro
      iframe Hgc Hopen Hmk
      ipureintro; exact hwf
  ihave Hau := bbolt.readAU_of_unversioned gd.names _ $$ Hau
  have h' := h false gd.db gd.names false (fun p => iprop(genCur γ.db q (some gd) ∗ bOpen γ qo ∗
    ghostVar γ.dmark (1 : Qp).half (some p.1 : Option Data) ∗ ⌜entWfD (fkEnt P) p.1⌝)) 1 false false false
  simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
  wp_apply h' $$ [$Hdb $Hlt $Hau] as %tx %err Hr
  icases Hr with (⟨%He, -, %D, Htx, %ν, ⟨Hgc, Hopen, Hmk, %hwf⟩, -⟩ | ⟨%He, -, Hlt, Hau⟩)
  · iapply HΦ
    ileft
    isplitr
    · ipureintro; exact He
    iframe Hgc
    iexists D
    iframe Htx Hopen Hmk
    ipureintro; exact hwf
  · iapply HΦ
    iright
    isplitr
    · ipureintro; exact He.1
    iframe Hlt
    imod readAU_fire_any gd.names (fun p => iprop(genCur γ.db q (some gd) ∗ bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half (some p.1 : Option Data) ∗ ⌜entWfD (fkEnt P) p.1⌝)) $$ Hau
      with ⟨%p, Hgc, Hopen, Hmk, -⟩
    imodintro
    iframe Hgc
    iexists p.1
    iframe Hopen Hmk

end proof

end EtcdGrove
end Perennial
