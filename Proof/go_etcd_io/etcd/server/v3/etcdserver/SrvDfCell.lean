/-
**The server's defragmentation cell** (#92 row 6b-1; `notes/defrag-proof/plan.md` §6.2, "Row 6b-1 as built"; ledger
2026-12-19 "row 6 stage 6b-1"): what a `Defragment` reader borrows the defragmentation's exclusive pieces from, after
`defragMu.Lock` (`backend.dfLend`).

- `srvBeDf d path` (persistent): what the server knows of its current backend `d` for a defragmentation, the facts
  `Defrag`'s pre names beside the pieces, in plain mode.
- `srvDfCell s γbe γlv γs path Tn`: an invariant over the cell's quarter of `γbe` at the current backend and one of four
  states, `γs` the cell's own ghost variable (one half held by whoever is active):
  - **free:** `srvBeDf`, `γs` whole, the path claim `bPathQ … 1 J` and the temporary names' slot `Tn`;
  - **lent:** `srvBeDf`, half of `γs` at `true`, the backend's key `dfKey` and the lending reader's share of `s.be`
    (`rfrac/2`, `bemuP rfrac`'s, which `RLock` gives): a writer, holding both halves of `s.be` under `Lock`, refutes it;
  - **writing:** half of `γs` at `false` and the whole of `s.be` (the writer holds the other half of `γs` and the
    pieces); a reader's share of `s.be` refutes it;
  - **closed:** the live flag discarded at `true`.
- `srvDfCell_lend`: the reader's lend law, `dfLend` of the cell, given the temporary names' slot's two conversion
  laws.

In 6b-1 nothing allocates the cell: `bemuP` holds the closed one (`srvDfIn`); 6b-2 adds this cell for plain mode, its
producers and writers, and fills `Tn` (the `db.tmp.*` names, after the audit of the carve). Lean-first.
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

/-- **What the server knows of its current backend for a defragmentation** (persistent), in plain mode: the backend at
its held resources, its commit invariant and tag, the safe-range keys' facts and the backend's file (`Defrag`'s pre
beside the pieces). -/
def srvBeDf (d : mvcc.KBReal) (path : GoString) : IProp GF :=
  iprop(∃ (gx : GName) (Pk Pkh Sv : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
      (Hk : backend.Data → IProp GF),
    backend.isBackendS d.γB d.P (mvccW gx) Pk Pkh Sv d.be Pr Hk ∗
    backend.cmtInvMH d.γB d.P (mvccW gx) Pk Pkh Pr (backend.BMode.plain : backend.BMode HasLC.hasLC GF) Hk ∗
    backend.bModeTag d.γB (backend.BMode.plain : backend.BMode HasLC.hasLC GF).tagOf ∗
    backend.defragKeysOk d.γB d.P ∗ backend.bFile d.γB path)

instance srvBeDf_persistent (d : mvcc.KBReal) (path : GoString) : Persistent (srvBeDf (GF := GF) d path) := by
  unfold srvBeDf; infer_instance

/-- **The cell's states** (see the file header): free, lent, writing, closed. -/
def srvDfBody (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) : IProp GF :=
  iprop(∃ d : mvcc.KBReal, dghostVar γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
    ((srvBeDf d path ∗ dghostVar γs (DFrac.own 1) false ∗ (∃ J : Fs.Ino, backend.bPathQ d.γB.db path 1 J) ∗ Tn) ∨
     (srvBeDf d path ∗ dghostVar γs (DFrac.own (1 : Qp).half) true ∗ backend.dfKey d.γB ∗
        srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be) ∨
     (dghostVar γs (DFrac.own (1 : Qp).half) false ∗ ∃ v : GoInterface, srvBeAddr s ↦ v) ∨
     dghostVar γlv DFrac.discard true))

/-- **The server's defragmentation cell** (persistent; see the file header). -/
def srvDfCell (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) : IProp GF :=
  inv srvDfN (srvDfBody s γbe γlv γs path Tn)

instance srvDfCell_persistent (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF) :
    Persistent (srvDfCell (GF := GF) s γbe γlv γs path Tn) := by
  unfold srvDfCell; infer_instance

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
`true`); the return finds its own lend by `γs` and puts the pieces back. `Tn`'s laws: its names as `dfgDir` and back. -/
theorem srvDfCell_lend (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (hTo : Tn ⊢ ∃ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir path j h)
    (hFrom : ∀ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir (GF := GF) path j h ⊢ Tn)
    (d : mvcc.KBReal) (qg ql : Qp) :
    srvDfCell s γbe γlv γs path Tn ⊢
      backend.dfLend d.γB (backend.BMode.plain : backend.BMode HasLC.hasLC GF) path
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (DFrac.own qg) (bkKey d) ∗ dghostVar γlv (DFrac.own ql) false) := by
  iintro #Hc
  unfold backend.dfLend
  iintro !> Hkey ⟨Hbe, Hg, Hlv⟩ Hlc
  iunfold srvDfCell at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d1, Hg1, Hst⟩
  icombine Hg Hg1 gives %Hag
  obtain ⟨-, Hk⟩ := Hag
  obtain ⟨hγ, hbe⟩ := bkKey_eq Hk
  rw [hγ, hbe]
  icases Hst with (⟨#Hdf, Hs, ⟨%J, Hp⟩, HT⟩ | ⟨-, -, Hk2, -⟩ | ⟨-, %v, Hw⟩ | #Hc1)
  rotate_left
  · -- lent: two keys
    iexfalso
    iunfold backend.dfKey at Hkey Hk2
    ihave Hf := token_exclusive (GF := GF) d1.γB.dfk $$ Hkey Hk2
    iexact Hf
  · -- writing: the whole of `s.be` and the reader's share
    iexfalso
    icases (typedPointsto_iface_valid (GF := GF) (srvBeAddr s) v (srvBeIface d1.be) (DFrac.own 1)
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
  ihave HT := hTo $$ HT
  icases HT with ⟨%j, %h, Hdir⟩
  imod Hclose $$ [Hg1 Hs1 Hkey Hbe] with -
  · inext; iunfold srvDfBody; iexists d1; iframe Hg1; iright; ileft; iframe Hdf Hs1 Hkey Hbe
  imodintro
  iexists J, j, h
  isplitl [Hp]
  · simp only [backend.dfPathC]; iexact Hp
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
  icases Hst with (⟨-, Hs, -, -⟩ | ⟨#Hdf2, Hs, Hkey, Hbe⟩ | ⟨Hs, -⟩ | #Hc1)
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
  ihave HT := hFrom j h' $$ Hdir'
  imod Hclose $$ [Hg2 Hs Hout HT] with -
  · inext; iunfold srvDfBody; iexists d2; iframe Hg2; ileft; iframe Hdf2 Hs HT
    iexists J; simp only [backend.dfPathOut]; iexact Hout
  imodintro
  iframe Hkey Hbe Hg Hlv

end defs

end EtcdGrove
end Perennial
