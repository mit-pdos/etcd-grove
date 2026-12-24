/-
**The server's defragmentation cell** (#92 row 6b-1; `notes/defrag-proof/plan.md` §6.2, "Row 6b-1 as built"; ledger
2026-12-19 "row 6 stage 6b-1"): what a `Defragment` reader borrows the defragmentation's exclusive pieces from, after
`defragMu.Lock` (`backend.dfLend`).

- `srvBeDf d path` (persistent): what the server knows of its current backend `d` for a defragmentation, the facts
  `Defrag`'s pre names beside the pieces, in the backend’s mode.
- `srvDfCell s γbe γlv γs path Tn P`: an invariant over the cell's share of `γbe` at the current backend and one of four
  states, `γs` the cell's own ghost variable (one half held by whoever is active):
  - **free:** `srvBeDf`, `γs` whole, the path claim (whole in plain mode, half in crash mode),
    the temporary names' slot `Tn` and a permit `P` the
    server never names (row 6c: codex-1's member half `runIdleB` in crash mode, `emp` in plain mode, from 6d);
  - **lent:** `srvBeDf`, half of `γs` at `true`, the backend's key `dfKey` and the lending reader's share of `s.be`
    (`rfrac/2`, `bemuP rfrac`'s, which `RLock` gives): a writer, holding both halves of `s.be` under `Lock`, refutes it;
  - **writing:** half of `γs` at `false` and the whole of `s.be` (the writer holds the other half of `γs` and the
    pieces); a reader's share of `s.be` refutes it;
  - **closed:** the live flag discarded at `true`.
- `srvDfCell_lend`: the reader's lend law, `dfLend` of the cell at any mode, given a caller-chosen conversion of the
  free state's movable pieces (`Tn`, `P`, the path claim) to what `Defrag` takes and back (`Back`: what the conversion
  keeps across the lend); `srvDfCell_lend_plain`, its plain instance over two laws of `Tn` alone.
- the writer's laws (`s.bemu`'s write side, the backend's swap and `Cleanup`): `srvDfCell_writeBegin` (free to writing:
  the free state's pieces out, `s.be` whole in), `srvDfCell_writeEnd` (writing to free at the new backend, `γbe` moved
  to it with the writer's three quarters, `s.be` out), `srvDfCell_writeClose` (writing to closed, the live flag
  flipped).

A reader uses agreement with the cell's share of `γbe`. A server that replaces its backend needs
the full quarter in `srvDfCellQ` so the writer can collect all shares and update the name.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragOk
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragHook

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api (mvccW)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What the server knows of its current backend for a defragmentation** (persistent), at its mode: the backend at
its held resources, its commit invariant and tag, the safe-range keys' facts and the backend's file (`Defrag`'s pre
beside the pieces). -/
def srvBeDfAt (d : mvcc.KBReal) (path : GoString) (md : backend.BMode HasLC.hasLC GF) : IProp GF :=
  iprop(∃ (gx : GName) (Pk Pkh Sv : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
      (Hk : backend.Data → IProp GF),
    backend.isBackendS d.γB d.P (mvccW gx) Pk Pkh Sv d.be Pr Hk ∗
    backend.cmtInvMH d.γB d.P (mvccW gx) Pk Pkh Pr md Hk ∗
    backend.bModeTag d.γB md.tagOf ∗
    backend.defragKeysOk d.γB d.P ∗ backend.bFile d.γB path ∗ backend.rdPool d.γB d.P d.be)

instance srvBeDfAt_persistent (d : mvcc.KBReal) (path : GoString) (md : backend.BMode HasLC.hasLC GF) :
    Persistent (srvBeDfAt d path md) := by unfold srvBeDfAt; infer_instance

/-- A replacement may change the inode and ghost names. Only the choice
of plain or crash mode remains fixed for the lifetime of the cell. -/
def srvBeDf (d : mvcc.KBReal) (path : GoString) (crash : Bool := false) : IProp GF :=
  if crash then
    iprop(∃ md : backend.BMode HasLC.hasLC GF, ⌜md.tagOf.isSome⌝ ∗ srvBeDfAt d path md)
  else srvBeDfAt d path .plain

instance srvBeDf_persistent (d : mvcc.KBReal) (path : GoString) (crash : Bool) :
    Persistent (srvBeDf (GF := GF) d path crash) := by
  cases crash <;> simp only [srvBeDf, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- In crash mode the member invariant owns the other half. -/
def srvDfPathQ (crash : Bool) : Qp := if crash then (1 : Qp).half else 1

/-- **The cell's states** (see the file header): free, lent, writing, closed. -/
def srvDfBody (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool := false) (qd : Qp := (1 : Qp).half.half) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, dghostVar γbe (DFrac.own qd) (bkKey d) ∗
    ((srvBeDf d path crash ∗ dghostVar γs (DFrac.own 1) false ∗ (∃ J : Fs.Ino, backend.bPathQ d.γB.db path (srvDfPathQ crash) J) ∗ Tn ∗
        P d.γB) ∨
     (srvBeDf d path crash ∗ dghostVar γs (DFrac.own (1 : Qp).half) true ∗ backend.dfKey d.γB ∗
        srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be) ∨
     (dghostVar γs (DFrac.own (1 : Qp).half) false ∗ srvBeAddr s ↦ srvBeIface d.be) ∨
     dghostVar γlv DFrac.discard true))

/-- The writer knows the exact share held by the cell. -/
def srvDfCellQ (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool := false) (qd : Qp := (1 : Qp).half.half) : IProp GF :=
  inv srvDfN (srvDfBody s γbe γlv γs path Tn P crash qd)

instance srvDfCellQ_persistent (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool) (qd : Qp) :
    Persistent (srvDfCellQ (GF := GF) s γbe γlv γs path Tn P crash qd) := by
  unfold srvDfCellQ; infer_instance

/-- Readers need agreement on the backend key, so any positive share suffices. -/
def srvDfCell (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool := false) : IProp GF :=
  iprop(∃ qd : Qp, srvDfCellQ s γbe γlv γs path Tn P crash qd)

instance srvDfCell_persistent (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool) :
    Persistent (srvDfCell (GF := GF) s γbe γlv γs path Tn P crash) := by
  unfold srvDfCell; infer_instance

theorem srvDfCellQ_forget (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : backend.BNames → IProp GF) (crash : Bool := false) (qd : Qp := (1 : Qp).half.half) :
    srvDfCellQ s γbe γlv γs path Tn P crash qd ⊢ srvDfCell s γbe γlv γs path Tn P crash := by
  iintro Hc
  iunfold srvDfCell
  iexists qd; iexact Hc

/-- The cell's key components: `bkKey` agreement gives the names and the location. -/
theorem bkKey_eq {d d' : mvcc.KBReal} (h : bkKey d = bkKey d') : d.γB = d'.γB ∧ d.be = d'.be :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Two halves of a ghost variable make it whole. -/
theorem dghostVar_halves_one (γ : GName) (b : Bool) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) b ∗ dghostVar γ (DFrac.own (1 : Qp).half) b ⊢
      dghostVar γ (DFrac.own 1) b := by
  have h := (dghostVar_fractional (GF := GF) γ b).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h.2

/-- The fractions of two points-tos of an interface-typed location compose (a heap points-to underneath). -/
theorem typedPointsto_iface_valid (l : Loc) (v1 v2 : GoInterface) (dq1 dq2 : DFrac) :
    typedPointsto (GF := GF) l v1 dq1 ∗ typedPointsto l v2 dq2 ⊢ ⌜✓ (dq1 • dq2)⌝ := by
  simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
  iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
  icombine H1 H2 gives %H
  ipureintro; exact H.1

/-- **The reader's lend law** (`dfLend` of the cell): a reader holding its share of `s.be` (`bemuP rfrac`'s), a part of
`γbe` (to agree on the backend) and a part of the live flag at `false` (to refute the closed state) lends them as `L`;
the first step takes the free state's pieces and leaves the lent state (the key, the share of `s.be`, half of `γs` at
`true`); the return finds its own lend by `γs` and puts the pieces back. The conversion (`hTo`, `hFrom`, the caller's,
row 6c): the slot `Tn`, the permit `P` and the path claim to the mode's path claim (`dfPathC`) and the directory with the
free temporary names (`dfgDir`), keeping `Back J j` across the lend, and back. -/
theorem srvDfCell_lend_with (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) (P : backend.BNames → IProp GF)
    (d : mvcc.KBReal) (md : backend.BMode HasLC.hasLC GF) (Back : Fs.Ino → Fs.Ino → IProp GF → IProp GF)
    (K : IProp GF) (hTo : ∀ J : Fs.Ino, K ∗ Tn ∗ P d.γB ∗ backend.bPathQ d.γB.db path (srvDfPathQ md.tagOf.isSome) J ⊢ |={⊤}=>
      ∃ (j : Fs.Ino) (h : Fs.NamesH) (U : IProp GF), backend.dfPathC d.γB md path J U ∗ backend.dfgDirM md.tagOf.isSome path j h ∗ Back J j U)
    (hFrom : ∀ (J j : Fs.Ino) (h : Fs.NamesH) (U : IProp GF),
      Back J j U ∗ backend.dfPathOut d.γB md path J U ∗ backend.dfgDirM md.tagOf.isSome path j h ⊢ |={⊤ \ ↑srvDfN}=>
        Tn ∗ P d.γB ∗ ∃ J' : Fs.Ino, backend.bPathQ d.γB.db path (srvDfPathQ md.tagOf.isSome) J')
    (qg ql : Qp) :
    srvDfCell s γbe γlv γs path Tn P md.tagOf.isSome ∗ □ K ⊢
      backend.dfLend d.γB md path
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (DFrac.own qg) (bkKey d) ∗ dghostVar γlv (DFrac.own ql) false) := by
  iintro ⟨#Hc, #HK⟩
  unfold backend.dfLend
  iintro !> Hkey ⟨Hbe, Hg, Hlv⟩ Hlc
  iunfold srvDfCell at Hc
  icases Hc with ⟨%qd, #Hc⟩
  iunfold srvDfCellQ at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d1, Hg1, Hst⟩
  icombine Hg Hg1 gives %Hag
  obtain ⟨-, Hk⟩ := Hag
  obtain ⟨hγ, hbe⟩ := bkKey_eq Hk
  rw [hγ, hbe]
  rw [hγ] at hTo hFrom
  icases Hst with (⟨#Hdf, Hs, ⟨%J, Hp⟩, HT, HP⟩ | ⟨-, -, Hk2, -⟩ | ⟨-, Hw⟩ | #Hc1)
  rotate_left
  · -- lent: two keys
    iexfalso
    iunfold backend.dfKey at Hkey Hk2
    ihave Hf := token_exclusive (GF := GF) d1.γB.dfk $$ Hkey Hk2
    iexact Hf
  · -- writing: the whole of `s.be` and the reader's share
    iexfalso
    icases (typedPointsto_iface_valid (GF := GF) (srvBeAddr s) (srvBeIface d1.be) (srvBeIface d1.be) (DFrac.own 1)
      (DFrac.own sync.rfrac.half)) $$ [$Hw $Hbe] with %Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · -- closed: the live flag
    iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own ql) true DFrac.discard $$ Hlv Hc1
    cases Hf
  -- free: lend
  imod dghostVar_update true γs false $$ Hs with Hs
  icases (dghostVar_split (GF := GF) γs true (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hs]
    with ⟨Hs1, Hs2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hs
  imod Hclose $$ [Hg1 Hs1 Hkey Hbe] with -
  · inext; iunfold srvDfBody; iexists d1; iframe Hg1; iright; ileft; iframe Hdf Hs1 Hkey Hbe
  -- The hook may need the full mask after the lend is recorded.
  imod (hTo J) $$ [$HK $HT $HP $Hp] with ⟨%j, %h, %U, Hpc, Hdir, Hback⟩
  imodintro
  iexists J, j, h, U
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hdir]
  · iexact Hdir
  -- the return
  iintro Hout ⟨%h', Hdir'⟩ Hlc2
  have Hsub : (↑srvDfN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc2 Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d2, Hg2, Hst⟩
  icombine Hg Hg2 gives %Hag2
  obtain ⟨-, Hk2⟩ := Hag2
  obtain ⟨hγ2, hbe2⟩ := bkKey_eq Hk2
  have e1 : d1.γB = d2.γB := hγ.symm.trans hγ2
  have e2 : d1.be = d2.be := hbe.symm.trans hbe2
  rw [e1, e2]
  rw [e1] at hFrom
  icases Hst with (⟨-, Hs, -, -, -⟩ | ⟨#Hdf2, Hs, Hkey, Hbe⟩ | ⟨Hs, -⟩ | #Hc1)
  · -- free: `γs` whole and the lender's half
    iexfalso
    icombine Hs Hs2 gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  rotate_left
  · -- writing: `γs` at `false`
    iexfalso
    icombine Hs2 Hs gives %Hv
    obtain ⟨-, Hv⟩ := Hv
    cases Hv
  · -- closed: the live flag
    iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own ql) true DFrac.discard $$ Hlv Hc1
    cases Hf
  -- lent: the lender's own; the pieces back, the key and the share of `s.be` out
  ihave Hs := dghostVar_halves_one γs true $$ [$Hs2 $Hs]
  imod dghostVar_update false γs true $$ Hs with Hs
  imod (hFrom J j h' U) $$ [$Hback $Hout $Hdir'] with ⟨HT, HP, Hpath⟩
  imod Hclose $$ [Hg2 Hs Hpath HT HP] with -
  · inext; iunfold srvDfBody; iexists d2; iframe Hg2; ileft; iframe Hdf2 Hs HT HP Hpath
  imodintro
  iframe Hkey Hbe Hg Hlv

/-- A conversion that uses only the resources in the cell. -/
theorem srvDfCell_lend (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn P : IProp GF)
    (d : mvcc.KBReal) (md : backend.BMode HasLC.hasLC GF) (Back : Fs.Ino → Fs.Ino → IProp GF)
    (hTo : ∀ J : Fs.Ino, Tn ∗ P ∗ backend.bPathQ d.γB.db path (srvDfPathQ md.tagOf.isSome) J ⊢ |={⊤}=>
      ∃ (j : Fs.Ino) (h : Fs.NamesH), backend.dfPathC d.γB md path J P ∗ backend.dfgDirM md.tagOf.isSome path j h ∗ Back J j)
    (hFrom : ∀ (J j : Fs.Ino) (h : Fs.NamesH),
      Back J j ∗ backend.dfPathOut d.γB md path J P ∗ backend.dfgDirM md.tagOf.isSome path j h ⊢ |={⊤ \ ↑srvDfN}=>
        Tn ∗ P ∗ ∃ J' : Fs.Ino, backend.bPathQ d.γB.db path (srvDfPathQ md.tagOf.isSome) J')
    (qg ql : Qp) :
    srvDfCell s γbe γlv γs path Tn (fun _ => P) md.tagOf.isSome ⊢
      backend.dfLend d.γB md path
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (DFrac.own qg) (bkKey d) ∗ dghostVar γlv (DFrac.own ql) false) := by
  iintro #Hc
  iapply srvDfCell_lend_with s γbe γlv γs path Tn (fun _ => P) d md (fun J j U => iprop(⌜U = P⌝ ∗ Back J j)) iprop(True)
    (fun J => by
      iintro ⟨-, H⟩
      imod (hTo J) $$ H with ⟨%j, %h, Hp, Hd, Hb⟩
      imodintro; iexists j, h, P; iframe Hp Hd Hb; ipureintro; rfl)
    (fun J j h U => by
      iintro ⟨⟨%he, Hb⟩, Hp, Hd⟩
      subst U
      iapply (hFrom J j h) $$ [$Hb $Hp $Hd]) qg ql $$ []
  iframe Hc
  iintro !>; itrivial

/-- **The plain lend** (6b-1's statement, the permit carried through): the slot's names as `dfgDir` and back, the path
claim whole (`dfPathC`/`dfPathOut` of `.plain`). -/
theorem srvDfCell_lend_plain (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn P : IProp GF)
    (hTo : Tn ⊢ ∃ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir path j h)
    (hFrom : ∀ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir (GF := GF) path j h ⊢ Tn)
    (d : mvcc.KBReal) (qg ql : Qp) :
    srvDfCell s γbe γlv γs path Tn (fun _ => P) ⊢
      backend.dfLend d.γB (backend.BMode.plain : backend.BMode HasLC.hasLC GF) path
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (DFrac.own qg) (bkKey d) ∗ dghostVar γlv (DFrac.own ql) false) := by
  apply srvDfCell_lend s γbe γlv γs path Tn P d .plain (fun _ _ => P) _ _ qg ql
  all_goals simp only [backend.dfgDirM, backend.BMode.tagOf, Option.isSome_none, srvDfPathQ, Bool.false_eq_true, ↓reduceIte]
  · intro J
    iintro ⟨HT, HP, Hp⟩
    ihave ⟨%j, %h, Hdir⟩ := hTo $$ HT
    imodintro
    iexists j, h
    iframe Hdir HP
    simp only [backend.dfPathC]; iexact Hp
  · intro J j h
    iintro ⟨HP, Hout, Hdir⟩
    ihave HT := hFrom j h $$ Hdir
    imodintro
    iframe HT HP
    iexists J; simp only [backend.dfPathOut]; iexact Hout

/-- **The writer's first step** (under `s.bemu`'s write lock, `s.be` whole: `bemuP 1`'s half and `srvBeOwn`'s): the free
state's pieces out at the cell's backend `d1` (`γbe`'s agreement: `d`'s key), `s.be` whole into the writing state, the
writer's half of `γs` at `false`. The lent state is refuted by the lender's share of `s.be`, the writing state by its
whole `s.be`, the closed one by the live flag. -/
theorem srvDfCell_writeBegin (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) (P : backend.BNames → IProp GF)
    (d : mvcc.KBReal) (qg ql : Qp) (crash : Bool := false) :
    srvDfCellQ s γbe γlv γs path Tn P crash ∗ dghostVar γbe (DFrac.own qg) (bkKey d) ∗
      dghostVar γlv (DFrac.own ql) false ∗ srvBeAddr s ↦ srvBeIface d.be ∗ £ 1 ={⊤}=∗
    dghostVar γbe (DFrac.own qg) (bkKey d) ∗ dghostVar γlv (DFrac.own ql) false ∗
      dghostVar γs (DFrac.own (1 : Qp).half) false ∗
      ∃ d1 : mvcc.KBReal, ⌜bkKey d1 = bkKey d⌝ ∗ srvBeDf d1 path crash ∗
        (∃ J : Fs.Ino, backend.bPathQ d1.γB.db path (srvDfPathQ crash) J) ∗ Tn ∗ P d1.γB := by
  iintro ⟨#Hc, Hg, Hlv, Hbe, Hlc⟩
  iunfold srvDfCellQ at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d1, Hg1, Hst⟩
  icombine Hg Hg1 gives %Hag
  obtain ⟨-, Hk⟩ := Hag
  icases Hst with (⟨#Hdf, Hs, Hp, HT, HP⟩ | ⟨-, -, -, Hw⟩ | ⟨-, Hw⟩ | #Hc1)
  rotate_left
  · -- lent: the lender's share of `s.be` and the whole
    iexfalso
    icases (typedPointsto_iface_valid (GF := GF) (srvBeAddr s) (srvBeIface d.be) (srvBeIface d1.be) (DFrac.own 1)
      (DFrac.own sync.rfrac.half)) $$ [$Hbe $Hw] with %Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · -- writing: two wholes of `s.be`
    iexfalso
    icases (typedPointsto_iface_valid (GF := GF) (srvBeAddr s) (srvBeIface d.be) (srvBeIface d1.be) (DFrac.own 1) (DFrac.own 1)) $$ [$Hbe $Hw]
      with %Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · -- closed: the live flag
    iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own ql) true DFrac.discard $$ Hlv Hc1
    cases Hf
  -- free: to writing
  icases (dghostVar_split (GF := GF) γs false (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hs]
    with ⟨Hs1, Hs2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hs
  imod Hclose $$ [Hg1 Hs1 Hbe] with -
  · inext; iunfold srvDfBody; iexists d1; iframe Hg1; iright; iright; ileft; iframe Hs1
    rw [← (bkKey_eq Hk).2]; iexact Hbe
  imodintro
  iframe Hg Hlv Hs2
  iexists d1
  iframe Hdf Hp HT HP
  ipureintro; exact Hk.symm

/-- **The writer's last step** (after the new backend `d'` is built, before `s.be`'s store): the writing state to the
free one at `d'`, with `d'`'s pieces; `γbe` moved to `d'` from the writer's three quarters (`q`) and the cell's; `s.be`
out, whole, for the store. The free state is refuted by `γs` whole, the lent one by `γs`'s value, the closed one by the
live flag. -/
theorem srvDfCell_writeEnd (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) (P : backend.BNames → IProp GF)
    (d0 d' : mvcc.KBReal) (q ql : Qp) (hq : q + (1 : Qp).half.half = 1) (crash : Bool := false) :
    srvDfCellQ s γbe γlv γs path Tn P crash ∗ dghostVar γs (DFrac.own (1 : Qp).half) false ∗
      dghostVar γbe (DFrac.own q) (bkKey d0) ∗ dghostVar γlv (DFrac.own ql) false ∗
      srvBeDf d' path crash ∗ (∃ J : Fs.Ino, backend.bPathQ d'.γB.db path (srvDfPathQ crash) J) ∗ Tn ∗ P d'.γB ∗ £ 1 ={⊤}=∗
    (∃ v : GoInterface, srvBeAddr s ↦ v) ∗ dghostVar γbe (DFrac.own q) (bkKey d') ∗
      dghostVar γlv (DFrac.own ql) false := by
  iintro ⟨#Hc, Hs, Hg, Hlv, #Hdf, Hp, HT, HP, Hlc⟩
  iunfold srvDfCellQ at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d1, Hg1, Hst⟩
  icombine Hg Hg1 gives %Hag
  obtain ⟨-, Hk⟩ := Hag
  rw [← Hk]
  icases Hst with (⟨-, Hs1, -, -, -⟩ | ⟨-, Hs1, -, -⟩ | ⟨Hs1, Hw⟩ | #Hc1)
  · -- free: `γs` whole and the writer's half
    iexfalso
    icombine Hs1 Hs gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · -- lent: `γs` at `true`
    iexfalso
    icombine Hs Hs1 gives %Hv
    obtain ⟨-, Hv⟩ := Hv
    cases Hv
  rotate_left
  · -- closed: the live flag
    iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own ql) true DFrac.discard $$ Hlv Hc1
    cases Hf
  -- writing: to free at `d'`
  ihave Hs := dghostVar_halves_one γs false $$ [$Hs $Hs1]
  have hf := (dghostVar_fractional (GF := GF) γbe (bkKey d0)).fractional q (1 : Qp).half.half
  rw [hq] at hf
  ihave Hgw := hf.2 $$ [$Hg $Hg1]
  imod dghostVar_update (bkKey d') γbe (bkKey d0) $$ Hgw with Hgw
  have hf' := (dghostVar_fractional (GF := GF) γbe (bkKey d')).fractional q (1 : Qp).half.half
  rw [hq] at hf'
  icases hf'.1 $$ Hgw with ⟨Hg, Hg1⟩
  imod Hclose $$ [Hg1 Hs HT HP Hp] with -
  · inext; iunfold srvDfBody; iexists d'; iframe Hg1; ileft; iframe Hdf Hs HT HP Hp
  imodintro
  iframe Hg Hlv; iexists (srvBeIface d1.be); iexact Hw

/-- **The writer closes the cell** (`Cleanup`, under the write lock, the live flag whole at `false`): the writing state to
the closed one, the live flag flipped to `true` for good, `s.be` out. -/
theorem srvDfCell_writeClose (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) (P : backend.BNames → IProp GF) (crash : Bool := false) :
    srvDfCellQ s γbe γlv γs path Tn P crash ∗ dghostVar γs (DFrac.own (1 : Qp).half) false ∗
      dghostVar γlv (DFrac.own 1) false ∗ £ 1 ={⊤}=∗
    (∃ v : GoInterface, srvBeAddr s ↦ v) ∗ dghostVar γlv DFrac.discard true := by
  iintro ⟨#Hc, Hs, Hlv, Hlc⟩
  iunfold srvDfCellQ at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d1, Hg1, Hst⟩
  icases Hst with (⟨-, Hs1, -, -, -⟩ | ⟨-, Hs1, -, -⟩ | ⟨-, Hw⟩ | #Hc1)
  · iexfalso
    icombine Hs1 Hs gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · iexfalso
    icombine Hs Hs1 gives %Hv
    obtain ⟨-, Hv⟩ := Hv
    cases Hv
  rotate_left
  · iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own 1) true DFrac.discard $$ Hlv Hc1
    cases Hf
  imod dghostVar_update true γlv false $$ Hlv with Hlv
  imod dghostVar_persist γlv 1 true $$ Hlv with #Hlv
  imod Hclose $$ [Hg1] with -
  · inext; iunfold srvDfBody; iexists d1; iframe Hg1; iright; iright; iright; iexact Hlv
  imodintro
  iframe Hlv; iexists (srvBeIface d1.be); iexact Hw

end defs

end EtcdGrove
end Perennial
